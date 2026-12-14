[CmdletBinding()]
param(
  [Parameter(Mandatory)][string]$Destination,
  [Parameter(Mandatory)][string]$DependencyCache,
  [string]$AuditSource = (Join-Path $PSScriptRoot '../audit/TopAudit.lean'),
  [string]$ToolchainBin = (Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'),
  [string]$Python = '[local path]',
  [ValidateSet(4,8,16,32)][int]$TreeGroupSize = 32,
  [ValidateRange(0,65536)][int]$MemoryLimitMiB = 0
)
$ErrorActionPreference = 'Stop'

function Hash-File([string]$File) {
  (Get-FileHash -LiteralPath $File -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Save-Job([string]$Path, $Job) {
  $json = ($Job | ConvertTo-Json -Depth 8) + "`n"
  [IO.File]::WriteAllText($Path, $json, [Text.UTF8Encoding]::new($false))
}

$dest = (Resolve-Path -LiteralPath $Destination).Path
$deps = (Resolve-Path -LiteralPath $DependencyCache).Path
$source = (Resolve-Path -LiteralPath $AuditSource).Path
$bin = (Resolve-Path -LiteralPath $ToolchainBin).Path
$lean = (Resolve-Path -LiteralPath (Join-Path $bin 'lean.exe')).Path
$checker = (Resolve-Path -LiteralPath (Join-Path $bin 'leanchecker.exe')).Path
$pythonExe = (Get-Command $Python -CommandType Application -ErrorAction Stop | Select-Object -First 1).Source
$measure = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot 'tools/measure.py')).Path
$tree = (Resolve-Path -LiteralPath (Join-Path $dest "tree-key-g$TreeGroupSize")).Path
$math = (Resolve-Path -LiteralPath (Join-Path $dest 'lean-project')).Path
$object = (Resolve-Path -LiteralPath (Join-Path $tree 'MergedAll.olean')).Path
$checked = Get-Content -Encoding UTF8 -Raw -LiteralPath (Join-Path $tree 'receipts/MergedAll-checked.json') | ConvertFrom-Json
$rootHash = Hash-File $object
if ($checked.olean -ne $rootHash) { throw 'The MergedAll object differs from its completed tree receipt.' }
$sourceHash = Hash-File $source
$receipts = (New-Item -ItemType Directory -Force -Path (Join-Path $dest 'receipts')).FullName
$top = Join-Path $receipts 'TopAudit.lean'
# The caller may pass the copy already in the run's receipts directory.
if (!(Test-Path -LiteralPath $top) -or (Hash-File $top) -ne $sourceHash) {
  Copy-Item -LiteralPath $source -Destination $top -Force
}
$manifest = Get-Content -Encoding UTF8 -Raw -LiteralPath (Join-Path $math 'lake-manifest.json') | ConvertFrom-Json
$paths = @($tree,(Join-Path $math '.lake/build/lib/lean'),(Join-Path $dest 'weights'))
$paths += @($manifest.packages | ForEach-Object { Join-Path (Join-Path $deps $_.name) '.lake/build/lib/lean' } |
    Where-Object { Test-Path -LiteralPath $_ -PathType Container })
$paths += @((Join-Path $dest 'domain'),(Join-Path $dest 'strict'))
foreach ($path in $paths) {
  if (!(Test-Path -LiteralPath $path -PathType Container)) { throw "Missing Lean import directory $path" }
}
$names = @('PN4.FinalAudit.lower_bound','PN4.FinalAudit.equality','PN4.FinalAudit.count',
  'PN4.Archive.MergedAll.rank_two_strict','PN4.reference_attains')
$previous = @{}
foreach ($name in @('LEAN_PATH','LEAN_SYSROOT','LEAN_NUM_THREADS','PATH','PYTHONUTF8')) {
  $previous[$name] = [Environment]::GetEnvironmentVariable($name,'Process')
}
$limits = @()
if ($MemoryLimitMiB) { $limits = @('--limit-mib',[string]$MemoryLimitMiB) }
Push-Location -LiteralPath $receipts
try {
  $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
  $env:LEAN_SYSROOT = Split-Path -Parent $bin
  $env:LEAN_NUM_THREADS = '1'
  $env:PATH = "$bin;$($previous['PATH'])"
  $env:PYTHONUTF8 = '1'
  $version = & $lean --version
  if ($LASTEXITCODE -ne 0 -or $version.Trim() -ne 'Lean (version 4.37.0-rc1, x86_64-w64-windows-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)') {
    throw 'The requested native Lean toolchain does not match the pinned release.'
  }
  $auditJob = Join-Path $receipts 'TopAudit.json'
  $auditLog = Join-Path $receipts 'TopAudit.log'
  $auditObject = Join-Path $receipts 'TopAudit.olean'
  & $pythonExe $measure @limits $auditJob $lean '-j1' "--root=$receipts" '-o' $auditObject $top
  if ($LASTEXITCODE -ne 0) { throw "TopAudit failed. See $auditLog" }
  $text = Get-Content -Encoding UTF8 -Raw -LiteralPath $auditLog
  $reports = [regex]::Matches($text, '(?m)^''([^'']+)'' (?:depends on axioms: \[([^\]\r\n]*)\]|does not depend on any axioms)\r?$')
  if ($reports.Count -ne $names.Count -or $text -cmatch '(?m)^PANIC\b') { throw "Unexpected TopAudit output. See $auditLog" }
  for ($i=0; $i -lt $names.Count; $i++) {
    if ($reports[$i].Groups[1].Value -cne $names[$i]) { throw "Unexpected declaration in $auditLog" }
    foreach ($axiom in ($reports[$i].Groups[2].Value -split ',')) {
      if ($axiom.Trim() -and $axiom.Trim() -cnotin @('propext','Classical.choice','Quot.sound')) {
        throw "Unapproved axiom in $($names[$i]): $axiom"
      }
    }
  }
  $rootJob = Join-Path $receipts 'RootRecheck.json'
  $rootLog = Join-Path $receipts 'RootRecheck.log'
  & $pythonExe $measure @limits $rootJob $checker '--verbose' 'MergedAll'
  if ($LASTEXITCODE -ne 0) { throw "RootRecheck failed. See $rootLog" }
  $lines = @(Get-Content -Encoding UTF8 -LiteralPath $rootLog)
  if ('replaying MergedAll' -cnotin $lines -or ($lines -cmatch '^PANIC\b')) { throw "No clean MergedAll replay recorded in $rootLog" }
  if ((Hash-File $object) -ne $rootHash -or (Hash-File $top) -ne $sourceHash) { throw 'Audit inputs changed during verification.' }
  $audit = Get-Content -Encoding UTF8 -Raw -LiteralPath $auditJob | ConvertFrom-Json
  $recheck = Get-Content -Encoding UTF8 -Raw -LiteralPath $rootJob | ConvertFrom-Json
  $audit | Add-Member -NotePropertyName 'source_sha256' -NotePropertyValue $sourceHash
  $audit | Add-Member -NotePropertyName 'audit_olean_sha256' -NotePropertyValue (Hash-File $auditObject)
  foreach ($job in @($audit,$recheck)) {
    $job | Add-Member -NotePropertyName 'merged_all_olean_sha256' -NotePropertyValue $rootHash
  }
  Save-Job $auditJob $audit
  Save-Job $rootJob $recheck
  $reports | ForEach-Object { $_.Value }
  Write-Output "Stock leanchecker replayed MergedAll ($rootHash)."
} finally {
  Pop-Location
  foreach ($name in $previous.Keys) { [Environment]::SetEnvironmentVariable($name,$previous[$name],'Process') }
}
