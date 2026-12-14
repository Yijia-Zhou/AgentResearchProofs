[CmdletBinding()]
param([string]$Destination)
$ErrorActionPreference = 'Stop'
if (!$Destination) {
    $Destination = Join-Path (Split-Path -Parent $PSScriptRoot) ('lean-replay-' + (Get-Date -Format 'yyyyMMdd-HHmmss'))
}
$root = [IO.Path]::GetFullPath($Destination)
if (Test-Path -LiteralPath $root) { throw "Choose a new directory for a source rebuild ($root)." }
$null = New-Item -ItemType Directory -Path $root
foreach ($name in 'PBE','PBE.lean','Audit.lean','Smoke.lean','lean-toolchain','lakefile.toml','lake-manifest.json','verify.ps1') {
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot $name) -Destination $root -Recurse
}
$packages = Join-Path $PSScriptRoot '.lake\packages'
if (Test-Path -LiteralPath $packages) {
    $null = New-Item -ItemType Directory -Path (Join-Path $root '.lake')
    $null = New-Item -ItemType Junction -Path (Join-Path $root '.lake\packages') -Target $packages
}
if (Test-Path -LiteralPath (Join-Path $root '.lake\build')) { throw 'Expected a new local build directory.' }
Write-Output "Rebuilding proof sources in $root"
& (Join-Path $PSHOME $(if ($PSVersionTable.PSEdition -eq 'Core') { 'pwsh.exe' } else { 'powershell.exe' })) -NoProfile -ExecutionPolicy Bypass -File (Join-Path $root 'verify.ps1')
exit $LASTEXITCODE
