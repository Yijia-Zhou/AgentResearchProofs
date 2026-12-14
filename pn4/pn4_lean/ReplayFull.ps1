[CmdletBinding()]
param(
  [Parameter(Mandatory)][string]$Destination,
  [ValidateSet('Prepare','Weights','Strict','Math','DomainData','Domain','Link','Join','Full')][string]$Stage = 'Full',
  [string]$Archive = (Join-Path $PSScriptRoot '../pn4_global_review/PN4_global_independent_review.zip'),
  [string]$DependencyCache = (Join-Path $PSScriptRoot '../AstraProof/.lake/packages'),
  [string]$ToolchainBin = (Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'),
  [string]$Python = '[local path]',
  [ValidateRange(1,4096)][int]$FrameSize = 256,
  [ValidateRange(1,128)][int]$FramesPerModule = 8,
  [ValidateSet(1,2,4)][int]$NumericThreads = 4,
  [ValidateSet(1,2)][int]$StrictWorkers = 1,
  [ValidateSet('Lean','Kernel')][string]$StrictEngine = 'Kernel',
  [ValidateSet('Lean','Kernel')][string]$DomainEngine = 'Kernel',
  [ValidateRange(1,4)][int]$KernelBranches = 4,
  [ValidateRange(1,4)][int]$DomainBranches = 2,
  [ValidateSet(4,8,16,32)][int]$TreeGroupSize = 32,
  [ValidateRange(0,16384)][int]$NumericMemoryMiB = 0,
  [ValidateRange(0,5387227)][int]$StartOrdinal = 0,
  [ValidateRange(0,5387228)][int]$Count = 0,
  [switch]$Resume
)
$ErrorActionPreference = 'Stop'
if (($StartOrdinal -or $Count) -and $Stage -notin @('Weights','Strict')) {
  throw 'A range applies to the Weights or Strict stage.'
}
if ((Test-Path -LiteralPath $Destination) -and !$Resume) { throw 'Choose a fresh replay directory or use -Resume.' }
$dst=(New-Item -ItemType Directory -Force -Path $Destination).FullName
$src=(Resolve-Path -LiteralPath $PSScriptRoot).Path
$zip=(Resolve-Path -LiteralPath $Archive).Path
$deps=(Resolve-Path -LiteralPath $DependencyCache).Path
$bin=(Resolve-Path -LiteralPath $ToolchainBin).Path
$lean=(Resolve-Path -LiteralPath (Join-Path $bin 'lean.exe')).Path
$numeric=Join-Path $dst 'numeric'
$weights=Join-Path $dst 'weights'
$strict=Join-Path $dst 'strict'
$inputDir=Join-Path $dst 'input'
$math=Join-Path $dst 'lean-project'
$domain=Join-Path $dst 'domain'
$layout=Join-Path $dst "tree-layout-g$TreeGroupSize"
$tree=Join-Path $dst "tree-key-g$TreeGroupSize"
if ((Get-FileHash -LiteralPath $zip).Hash -ne 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96') {
  throw 'Incorrect PN4 review archive.'
}
function Invoke-Python([string[]]$Arguments) {
  & $Python @Arguments
  if ($LASTEXITCODE) { throw "Native command failed ($LASTEXITCODE) running $($Arguments[0])" }
}
function Build-CheckedKernel([string]$Source, [string]$Entry, [string]$Target) {
  $files=@($Entry,'lakefile.toml','lean-toolchain')
  if ($Target -eq 'domain-kernel' -and (Test-Path -LiteralPath (Join-Path $Source 'DomainKernelJoin.lean'))) {
    $files+='DomainKernelJoin.lean'
  }
  $key=($files | ForEach-Object {
    (Get-FileHash -LiteralPath (Join-Path $Source $_)).Hash.Substring(0,12)
  }) -join '-'
  $dir=(New-Item -ItemType Directory -Force -Path (Join-Path $dst "driver/$key")).FullName
  foreach ($file in $files) {
    $from=Join-Path $Source $file
    $to=Join-Path $dir $file
    if (!(Test-Path -LiteralPath $to)) { Copy-Item -LiteralPath $from -Destination $to }
    if ((Get-FileHash -LiteralPath $from).Hash -ne (Get-FileHash -LiteralPath $to).Hash) {
      throw "Driver source integrity check failed for $file"
    }
  }
  $oldCompilerPath=$env:PATH
  Push-Location -LiteralPath $dir
  try {
    $env:PATH="$bin;$oldCompilerPath"
    & (Join-Path $bin 'lake.exe') build $Target | Out-Host
    if ($LASTEXITCODE) { throw "Native Lean kernel driver build failed for $Target" }
  } finally { $env:PATH=$oldCompilerPath; Pop-Location }
  return (Join-Path $dir ".lake/build/bin/$Target.exe")
}
function Invoke-DomainPhase([string]$Source, [bool]$DataOnly) {
  $argsDomain=@{Destination=$domain;Archive=$zip;Packages=$deps;Workers=1;Python=$Python;Bin=$bin;
    Resume=(Test-Path -LiteralPath $domain);DataOnly=$DataOnly}
  if ($DomainEngine -eq 'Kernel') {
    $argsDomain.KernelDriver=Build-CheckedKernel (Join-Path $Source 'tools/kernel_domain') 'DomainKernel.lean' 'domain-kernel'
    $argsDomain.KernelBranches=$DomainBranches
    $argsDomain.KernelLimitMiB=if($NumericMemoryMiB){$NumericMemoryMiB}else{3072}
  }
  & (Join-Path $Source 'tools/cert_domain_replay.ps1') @argsDomain
}
$env:PYTHONUTF8='1'
$env:LEAN_NUM_THREADS='1'
$savedPath=$env:LEAN_PATH
Push-Location -LiteralPath $src
try {
  $prep=@('tools/cross_numeric_replay.py',$numeric,'--with-model','--lean',$lean,'--archive',$zip)
  if (Test-Path -LiteralPath $numeric) { $prep += '--resume' }
  Invoke-Python $prep
  Invoke-Python @('tools/strict_bank.py',$zip,$inputDir,'--prepare-only')
  if ($Stage -eq 'Prepare') { return }
  if ($Stage -eq 'DomainData') { Invoke-DomainPhase $src $true; return }
  $env:LEAN_PATH=$numeric
  $range=@()
  if ($StartOrdinal) { $range+=@('--start',[string]$StartOrdinal) }
  if ($Count) { $range+=@('--count',[string]$Count) }
  $memory=@()
  if ($NumericMemoryMiB) { $memory=@('--limit-mib',[string]$NumericMemoryMiB) }
  if ($Stage -in @('Weights','Full')) {
    Invoke-Python (@('tools/cross_bank.py','weights',$weights,'--model','--size','2048','--lean',$lean)+$range+$memory)
  }
  if ($Stage -in @('Strict','Full')) {
    $cfg=@{ frame_size=$FrameSize; frames_per_module=$FramesPerModule; evaluator='Full.checkModel' }
    $cfgPath=Join-Path $dst 'strict-config.json'
    if (Test-Path -LiteralPath $cfgPath) {
      $old=Get-Content -Raw -Encoding UTF8 -LiteralPath $cfgPath | ConvertFrom-Json
      foreach ($key in $cfg.Keys) { if ($old.$key -ne $cfg[$key]) { throw "Changed strict bank parameter $key" } }
    } else {
      $cfg | ConvertTo-Json | Set-Content -Encoding utf8 -LiteralPath $cfgPath
    }
    $strictArgs=@('tools/cross_bank.py','strict',$strict,'--index',(Join-Path $inputDir 'strict-index.bin'),
      '--model','--dense','--size',[string]$FrameSize,'--group-size',[string]$FramesPerModule,
      '--threads',[string]$NumericThreads,'--workers',[string]$StrictWorkers,'--lean',$lean)+$range
    if ($StrictEngine -eq 'Kernel') {
      if ($StrictWorkers -ne 1) { throw 'The checked-term engine runs its branches inside one native process.' }
      $exe=Build-CheckedKernel (Join-Path $src 'tools/kernel_frames') 'KernelFrames.lean' 'kernel-frames'
      $limit=if ($NumericMemoryMiB) { $NumericMemoryMiB } else { 3072 }
      Invoke-Python ($strictArgs+@('--kernel-driver',$exe,'--branches',[string]$KernelBranches,'--limit-mib',[string]$limit))
    } elseif ($StrictWorkers -eq 1) {
      Invoke-Python ($strictArgs+$memory)
    } else {
      $totalLimit=if ($NumericMemoryMiB) { $NumericMemoryMiB } else { 3072 }
      $report=Join-Path $dst "strict-run-$StartOrdinal-$Count.json"
      Invoke-Python (@('tools/measure.py','--limit-mib',[string]$totalLimit,$report,$Python)+$strictArgs)
    }
  }
  if ($Stage -in @('Weights','Strict')) { return }
  if ($Stage -in @('Link','Join')) {
    Invoke-Python @('tools/cross_bank.py','weights',$weights,'--size','2048','--model','--verify-only')
    if ($Stage -eq 'Join') {
      Invoke-Python @('tools/cross_bank.py','strict',$strict,'--index',(Join-Path $inputDir 'strict-index.bin'),
        '--model','--dense','--size',[string]$FrameSize,'--group-size',[string]$FramesPerModule,'--verify-only')
      Invoke-Python @('tools/cert_domain_run.py',$lean,$domain,'--verify-only')
      if ($DomainEngine -eq 'Kernel') {
        Invoke-Python @('tools/domain_kernel_bank.py',$lean,$domain,'--archive',$zip,'--verify-only')
      }
    }
  }
  $continueMath=Test-Path -LiteralPath $math
  $verifyOnly=Test-Path -LiteralPath (Join-Path $math 'receipts/audit-inputs.json')
  $mathArgs=@{Destination=$math;Jobs=1;Archive=$zip;DependencyCache=$deps;ToolchainBin=$bin;Python=$Python;Resume=$continueMath}
  if ($verifyOnly) {
    try { & (Join-Path $src 'Replay.ps1') @mathArgs -VerifyOnly }
    catch {
      Write-Output "Rechecking the frozen math build after saved audit verification failed: $_"
      & (Join-Path $src 'Replay.ps1') @mathArgs
    }
  } else { & (Join-Path $src 'Replay.ps1') @mathArgs }
  Push-Location -LiteralPath $math
  try {
    $lib=Join-Path $math '.lake/build/lib/lean'
    $manifest=Get-Content -Encoding UTF8 -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json
    $libs=@($lib,$weights)+@($manifest.packages | ForEach-Object { Join-Path (Join-Path $deps $_.name) '.lake/build/lib/lean' })
    $env:LEAN_PATH=$libs -join [IO.Path]::PathSeparator
    $builder=@('tools/build_modules.py','--jobs','1','--resume','--lean',$lean,'--cache',$deps)
    if ($Stage -ne 'Domain') {
      Invoke-Python ($builder+@('PN4.CrossModelCalibration','PN4.CrossFrameWords','PN4.CrossLeafBatchSound',
        'PN4.CrossLeafBankShape','PN4.BankGlueCaps','PN4.BankGlueDomain','PN4.BankShapePacked',
        'PN4.KeyScan','PN4.KeyStrict','PN4.KeyRaw','PN4.Rank'))
      if ($Stage -eq 'Math') { return }
      Invoke-Python @('tools/cross_calibration_link.py',$weights,'--model','--lean',$lean)
      Invoke-Python ($builder+@('--extra-lib',$weights,'PN4.CrossLeafModelBankSound'))
      if ($Stage -eq 'Link') { return }
    }
    if ($Stage -in @('Domain','Full')) {
      Invoke-DomainPhase $math $false
      if ($Stage -eq 'Domain') { return }
    }
    $settings=Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $dst 'strict-config.json') | ConvertFrom-Json
    if ($settings.frame_size -ne $FrameSize -or $settings.frames_per_module -ne $FramesPerModule) {
      throw 'The requested tree must use the frame sizes that were actually verified.'
    }
    Invoke-Python @('tools/cert_bank_glue.py',$zip,'--all','--out',$layout,'--max-leaves','1024',
      '--group-size',[string]$TreeGroupSize,'--shape-format','packed','--cross-model','--cross-size',[string]$FrameSize,
      '--cross-group-size',[string]$FramesPerModule)
    Invoke-Python @('tools/key_tree.py',$layout,$tree)
    Invoke-Python @('tools/cert_merge.py',$zip,'--all','--bank-chunks','--out',$tree,
      '--max-leaves','1024','--group-size',[string]$TreeGroupSize,'--max-parts','64')
    Invoke-Python @('tools/cert_compile.py',$lean,(Join-Path $tree 'MergedAll-order.json'),
      '--bank-dir',$domain,'--bank-dir',$strict,'--resume')
    Get-Content -Encoding UTF8 -LiteralPath (Join-Path $tree 'receipts/MergedAll.log')
  } finally { Pop-Location }
} finally {
  $env:LEAN_PATH=$savedPath
  Pop-Location
}
