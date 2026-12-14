param([string]$Project = (Split-Path -Parent $PSScriptRoot), [int]$Jobs = 3)
$ErrorActionPreference = 'Stop'
if ($Jobs -lt 1) { throw 'Jobs must be positive' }
Push-Location -LiteralPath $Project
try {
    $names = @(Get-ChildItem -LiteralPath 'PN4' -Filter 'LocalCapData???.lean' |
        Where-Object { $_.BaseName -match '^LocalCapData[0-9]{3}$' } |
        Sort-Object Name | ForEach-Object { 'PN4.' + $_.BaseName })
    if ($names.Count -ne 65) { throw "Expected 65 cap blocks, found $($names.Count)" }
    for ($offset = 0; $offset -lt $names.Count; $offset += $Jobs) {
        $end = [Math]::Min($names.Count - 1,$offset + $Jobs - 1)
        $targets = @($names[$offset..$end])
        & "$Project/tools/local-lake.ps1" build @targets
        if ($LASTEXITCODE -ne 0) { throw "Failed cap block group $offset..$end" }
    }
    & "$Project/tools/local-lake.ps1" build 'PN4.LocalCapData'
    if ($LASTEXITCODE -ne 0) { throw 'Failed cap proof aggregation' }
} finally { Pop-Location }
