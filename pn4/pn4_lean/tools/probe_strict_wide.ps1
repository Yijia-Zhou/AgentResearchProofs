param(
  [ValidateSet(1,16,64)][int]$Count=16,
  [Parameter(Mandatory=$true)][string]$Build,
  [Parameter(Mandatory=$true)][string]$TableLib,
  [string]$Tools='[local path]',
  [string]$Python='[local path]'
)
$ErrorActionPreference='Stop'
$root=(Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$dest=[System.IO.Path]::GetFullPath($Build)
$mods=Join-Path $dest 'PN4'
New-Item -ItemType Directory -Force -Path $mods | Out-Null
foreach($name in @('Certificate','CertificateSamples','EqualityFastCore','EqualityPacked','EqualityGridCore')) {
  Copy-Item -LiteralPath (Join-Path $root ".lake/build/lib/lean/PN4/$name.olean") -Destination $mods
}
foreach($name in @('LogGridLookup','LogGridCore')) {
  Copy-Item -LiteralPath (Join-Path $TableLib "PN4/$name.olean") -Destination $mods
}
$lean=Join-Path $Tools 'lean.exe'
$env:LEAN_PATH=$dest
Push-Location $root
try {
  foreach($name in @('StrictWideConstants','StrictWideCore')) {
    & $lean '-j1' '-o' (Join-Path $mods "$name.olean") "PN4/$name.lean"
    if($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
  }
  $name="strict$Count-wide"
  $source=Get-Content -Encoding UTF8 -Raw ("certificates/strict{0}-grid.lean" -f [Math]::Max($Count,16))
  if($Count -eq 1) { $source=[regex]::Replace($source,'(?s)(def batch : List Nat := \[\s+0x[0-9a-f]+),.*?\]', '$1]') }
  $source=$source.Replace('import PN4.EqualityGridCore','import PN4.StrictWideCore').Replace('PN4.StrictFast.gridCheck','PN4.StrictWide.check')
  $module=Join-Path $dest "$name.lean"
  Set-Content -Encoding utf8NoBOM -LiteralPath $module $source
  Push-Location $dest
  try {
    & $Python (Join-Path $root 'tools/measure.py') (Join-Path $dest "$name.json") $lean '-j1' '-o' "$name.olean" "$name.lean"
    if($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
  } finally {Pop-Location}
} finally {Pop-Location}

