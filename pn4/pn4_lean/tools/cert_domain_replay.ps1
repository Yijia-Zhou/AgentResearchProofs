[CmdletBinding()]
param(
  [Parameter(Mandatory)][string]$Destination,
  [string]$Archive = (Join-Path $PSScriptRoot '../../pn4_global_review/PN4_global_independent_review.zip'),
  [string]$Python = '[local path]',
  [string]$Bin = (Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'),
  [ValidateRange(1,8)][int]$Workers = 1,
  [string]$KernelDriver,
  [ValidateRange(1,4)][int]$KernelBranches = 4,
  [ValidateRange(512,16384)][int]$KernelLimitMiB = 3072,
  [switch]$DataOnly,
  [string]$Packages = (Join-Path $PSScriptRoot '../.lake/packages'),
  [switch]$Resume
)
$ErrorActionPreference = 'Stop'
$project = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$Packages = (Resolve-Path -LiteralPath $Packages).Path
$inputZip = (Resolve-Path -LiteralPath $Archive).Path
if ((Get-FileHash -LiteralPath $inputZip).Hash -ne 'e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96') { throw 'Unexpected review archive' }
if ((Test-Path -LiteralPath $Destination) -and !$Resume) { throw 'Choose an empty destination or use -Resume' }
$out = (New-Item -ItemType Directory -Path $Destination -Force).FullName
$libs = (New-Item -ItemType Directory -Path (Join-Path $out 'PN4') -Force).FullName
$lean = (Resolve-Path (Join-Path $Bin 'lean.exe')).Path
$version = & $lean --version
if ($version -notmatch 'version 4\.37\.0-rc1') { throw 'Wrong toolchain' }
Copy-Item -LiteralPath (Join-Path $project 'PN4/CertificateDomainInt.lean') -Destination (Join-Path $libs 'CertificateDomainInt.lean')
& $Python (Join-Path $PSScriptRoot 'cert_domain.py') $inputZip --fast --out $out
if ($LASTEXITCODE) { throw 'Failed to generate the original domain batches' }
$priorPath=$env:LEAN_PATH
$priorThreads=$env:LEAN_NUM_THREADS
Push-Location -LiteralPath $project
try {
  $env:LEAN_PATH=$out
  $env:LEAN_NUM_THREADS='1'
  & $lean '-j' '1' ('--root='+$out) -o (Join-Path $libs 'CertificateDomainInt.olean') (Join-Path $libs 'CertificateDomainInt.lean')
  if ($LASTEXITCODE) { throw 'Failed to compile integer kernel' }
  if ($KernelDriver) {
    & $Python tools/domain_kernel_bank.py $lean $out --archive $inputZip --driver $KernelDriver --branches $KernelBranches --limit-mib $KernelLimitMiB
  } else {
    & $Python tools/cert_domain_run.py $lean $out --jobs $Workers
  }
  if ($LASTEXITCODE) { throw 'Domain batch failed. Inspect the matching JSON under receipts.' }
  if ($DataOnly) { return }
  $manifest = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $project 'lake-manifest.json') | ConvertFrom-Json
  $paths = @($out) + @($manifest.packages | ForEach-Object {
    Join-Path (Join-Path $Packages $_.name) '.lake/build/lib/lean'
  })
  $env:LEAN_PATH=$paths -join [IO.Path]::PathSeparator
  & $Python tools/stage_math_cache.py $project $out PN4.CertificateDomainPacked PN4.CertificateDomainInt --keep PN4.CertificateDomainInt --lean $lean
  if ($LASTEXITCODE) { throw 'Failed to stage the physical checker dependencies' }
  Copy-Item -LiteralPath (Join-Path $project 'PN4/CertificateDomainIntSound.lean') -Destination (Join-Path $libs 'CertificateDomainIntSound.lean')
  & $Python tools/measure.py (Join-Path $out 'receipts/CertificateDomainIntSound.json') $lean '-j' '1' ('--root='+$out) -o (Join-Path $libs 'CertificateDomainIntSound.olean') (Join-Path $libs 'CertificateDomainIntSound.lean')
  if ($LASTEXITCODE) { throw 'Failed to compile physical checker soundness' }
  & $Python tools/cert_domain_finish.py $lean $out
  if ($LASTEXITCODE) { throw 'Failed to assemble the domain proofs' }
} finally {
  $env:LEAN_PATH=$priorPath
  $env:LEAN_NUM_THREADS=$priorThreads
  Pop-Location
}
