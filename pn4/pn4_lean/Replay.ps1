[CmdletBinding()]
param(
  [string]$Destination = (Join-Path $PSScriptRoot ('../pn4_replay_' + [guid]::NewGuid().ToString('N').Substring(0,8))),
  [string]$Archive = (Join-Path $PSScriptRoot '../pn4_global_review/PN4_global_independent_review.zip'),
  [string]$DependencyCache = (Join-Path $PSScriptRoot '../AstraProof/.lake/packages'),
  [string]$ToolchainBin = (Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'),
  [string]$Python = '[local path]',
  [ValidateRange(1,8)][int]$Jobs = 1,
  [switch]$Resume,
  [switch]$VerifyOnly
)
$ErrorActionPreference = 'Stop'
if ($VerifyOnly) { $Resume=$true }
if (!$Resume -and (Test-Path -LiteralPath $Destination)) { throw 'The replay destination must be new.' }
if ((Get-FileHash -LiteralPath $Archive).Hash -ne 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96') { throw 'Archive SHA-256 mismatch' }
$Archive = (Resolve-Path -LiteralPath $Archive).Path
$lake = (Resolve-Path -LiteralPath (Join-Path $ToolchainBin 'lake.exe')).Path
$lean = (Resolve-Path -LiteralPath (Join-Path $ToolchainBin 'lean.exe')).Path
$deps = (Resolve-Path -LiteralPath $DependencyCache).Path
$dst = if ($Resume) { (Resolve-Path -LiteralPath $Destination).Path } else { (New-Item -ItemType Directory -Path $Destination).FullName }
$snapshotArgs = @((Join-Path $PSScriptRoot 'tools/replay_snapshot.py'),$PSScriptRoot,$dst)
if ($VerifyOnly) { $snapshotArgs += '--verify-only' }
& $Python @snapshotArgs
if ($LASTEXITCODE) { throw 'Frozen source verification failed' }
$builder = Join-Path $dst 'tools/build_modules.py'
if ($Resume -and !(Select-String -LiteralPath $builder -SimpleMatch "p.add_argument('--resume'" -Quiet)) {
  # The December 2 snapshot predates resumable builds. Keep its immutable
  # mathematical sources and record the newer dependency scheduler used.
  $builder = Join-Path $PSScriptRoot 'tools/build_modules.py'
}
Push-Location -LiteralPath $dst
try {
  if (!(Test-Path -LiteralPath '.lake/packages')) {
    if ($VerifyOnly) { throw 'Missing clean dependency cache junction' }
    New-Item -ItemType Directory -Force '.lake','receipts' | Out-Null
    New-Item -ItemType Junction -Path '.lake/packages' -Target $deps | Out-Null
  }
  $linked=@((Get-Item -Force -LiteralPath '.lake/packages').Target)
  if ($linked.Count -ne 1 -or [IO.Path]::GetFullPath($linked[0]) -ne [IO.Path]::GetFullPath($deps)) {
    throw 'The supplied dependency cache differs from the frozen junction'
  }
  $env:PATH = "$ToolchainBin;$env:PATH"
  $env:PYTHONUTF8 = '1'
  $manifest = Get-Content -Encoding UTF8 -Raw 'lake-manifest.json' | ConvertFrom-Json
  $env:GIT_CONFIG_COUNT = [string]$manifest.packages.Count
  $i = 0
  foreach ($package in $manifest.packages) {
    $repo = (Join-Path $deps $package.name).Replace('\','/')
    [Environment]::SetEnvironmentVariable("GIT_CONFIG_KEY_$i",'safe.directory')
    [Environment]::SetEnvironmentVariable("GIT_CONFIG_VALUE_$i",$repo)
    $i++
  }
  foreach ($package in $manifest.packages) {
    $repo = (Join-Path $deps $package.name).Replace('\','/')
    $hash = & git -c "safe.directory=$repo" -C $repo rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $hash -ne $package.rev) { throw "Dependency mismatch in $repo" }
  }
  $version = & $lean --version
  if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.0-rc1') { throw "Unexpected Lean: $version" }
  if (Test-Path -LiteralPath 'receipts/toolchain.txt') {
    if ((Get-Content -Encoding UTF8 -Raw 'receipts/toolchain.txt').Trim() -ne $version) { throw 'Original replay toolchain differs' }
  } else {
    if ($VerifyOnly -or (Test-Path -LiteralPath 'receipts/modules.jsonl')) { throw 'Missing original toolchain receipt' }
    $version | Set-Content -LiteralPath 'receipts/toolchain.txt' -Encoding utf8
  }
  function Invoke-Stage([string]$Name, [string[]]$Command) {
    & $Python tools/measure.py "receipts/$Name.json" @Command
    if ($LASTEXITCODE -ne 0) { throw "$Name failed. See $dst/receipts/$Name.log" }
  }
  $buildArgs = @($Python,$builder,'--jobs',[string]$Jobs,'--lean',$lean,'--cache',$deps,'PN4')
  if ($VerifyOnly) {
    if (!(Select-String -LiteralPath $builder -SimpleMatch "p.add_argument('--verify-only'" -Quiet)) { throw 'The frozen scheduler has no verification-only mode' }
    & $Python $builder '--verify-only' '--lean' $lean '--cache' $deps 'PN4'
    if ($LASTEXITCODE) { throw 'The project has incomplete or changed build receipts' }
    $prior=Get-Content -Raw -Encoding UTF8 -LiteralPath 'receipts/audit-inputs.json' | ConvertFrom-Json
    foreach ($file in @('Audit.lean','.lake/build/lib/lean/PN4.olean','receipts/audit.log','receipts/audit.json')) {
      if ($prior.$file -ne (Get-FileHash -LiteralPath $file).Hash) { throw "Changed audit input or output: $file" }
    }
    if ((Get-Content -Raw -Encoding UTF8 -LiteralPath 'receipts/audit.json' | ConvertFrom-Json).exit_code -ne 0) { throw 'The stored audit failed' }
  } else {
    [ordered]@{path=$builder;sha256=(Get-FileHash -LiteralPath $builder).Hash} |
      ConvertTo-Json | Set-Content -LiteralPath 'receipts/builder.json' -Encoding utf8
    Invoke-Stage 'samples' @($Python, 'tools/cert_samples.py', $Archive, '--out', 'receipts/samples.lean')
    if ($Resume -and (Test-Path -LiteralPath 'receipts/modules.jsonl')) { $buildArgs += '--resume' }
    Invoke-Stage $(if ($Resume) { 'build-resume' } else { 'build' }) $buildArgs
    Invoke-Stage 'audit' @($lake, 'env', 'lean', 'Audit.lean')
  }
  if ((Get-FileHash 'receipts/samples.lean').Hash -ne (Get-FileHash 'PN4/CertificateSamples.lean').Hash) { throw 'Sample regeneration differs' }
  $audit = Get-Content -Encoding UTF8 -Raw 'receipts/audit.log'
  $requested = @(Select-String -LiteralPath 'Audit.lean' -Pattern '^#print axioms (\S+)$' | ForEach-Object { $_.Matches[0].Groups[1].Value })
  foreach ($name in $requested) {
    $pattern = "'" + [regex]::Escape($name) + "' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    $entry = [regex]::Match($audit,$pattern)
    if (!$entry.Success) { throw "Missing audit for $name" }
    foreach ($ax in ($entry.Groups[1].Value -split ', ')) {
      if ($ax -and $ax -notin @('propext','Classical.choice','Quot.sound')) { throw "$name uses $ax" }
    }
  }
  $bad = Get-ChildItem -Recurse -Filter '*.lean' 'PN4' | Select-String -Pattern '\b(sorry|admit|axiom|native_decide|sorryAx)\b'
  if ($bad) { throw "Source check failed: $bad" }
  $canSaveAudit = !$VerifyOnly -and (Select-String -LiteralPath $builder -SimpleMatch "p.add_argument('--verify-only'" -Quiet)
  if ($canSaveAudit) {
    $latest=@{}
    foreach ($line in [IO.File]::ReadLines((Join-Path $dst 'receipts/modules.jsonl'))) {
      $record=$line | ConvertFrom-Json
      $latest[$record.module]=$record
    }
    $canSaveAudit = @($latest.Values | Where-Object { !$_.olean_sha256 }).Count -eq 0
  }
  if ($canSaveAudit) {
    $auditInputs=[ordered]@{}
    foreach ($file in @('Audit.lean','.lake/build/lib/lean/PN4.olean','receipts/audit.log','receipts/audit.json')) {
      $auditInputs[$file]=(Get-FileHash -LiteralPath $file).Hash
    }
    $auditInputs | ConvertTo-Json | Set-Content -LiteralPath 'receipts/audit-inputs.json' -Encoding utf8
  }
  Write-Output "Verified $($requested.Count) declarations in $dst"
} finally { Pop-Location }
