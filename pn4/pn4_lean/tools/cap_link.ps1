param(
    [Parameter(Mandatory=$true)][string]$CapRun,
    [string]$Project = (Split-Path -Parent $PSScriptRoot),
    [string]$Lean = '[local path]',
    [string]$Python = '[local path]'
)
$ErrorActionPreference = 'Stop'
$Project = (Resolve-Path -LiteralPath $Project).Path
$CapRun = (Resolve-Path -LiteralPath $CapRun).Path
$receipt = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $CapRun 'receipt.json') | ConvertFrom-Json
if ($receipt.checked_blocks -ne 65) { throw 'Missing complete clean cap batch run' }
foreach ($prop in $receipt.sources_sha256.PSObject.Properties) {
    $current = Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $Project ('PN4/'+$prop.Name))
    if ($current.Hash -ne $prop.Value) { throw "Source mismatch for $($prop.Name)" }
}
$paths = @((Join-Path $CapRun 'build'), (Join-Path $Project '.lake/build/lib/lean'))
$paths += (Get-ChildItem -Directory -LiteralPath (Join-Path $Project '.lake/packages') | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
})
# Lean resolves one package namespace from a single root. Supply the previously
# built mathematical dependencies while preserving the freshly checked cap .oleans.
$compiled = Join-Path $Project '.lake/build/lib/lean/PN4'
foreach ($f in (Get-ChildItem -LiteralPath $compiled -File)) {
    if ($f.Name -notmatch '\.(?:olean(?:\.(?:private|server))?|ir)$') { continue }
    if ($f.Name -match '^LocalCapData[0-9]{3}\.' -or $f.Name -match '^(LocalPackedCore|LocalCapDataRows|LocalCapData|LocalVerifiedCaps)\.') { continue }
    Copy-Item -LiteralPath $f.FullName -Destination (Join-Path $CapRun ('build/PN4/'+$f.Name))
}
$previous = $env:LEAN_PATH
Push-Location -LiteralPath $CapRun
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    foreach ($name in @('LocalCapData','LocalVerifiedCaps')) {
        Copy-Item -LiteralPath (Join-Path $Project ('PN4/'+$name+'.lean')) -Destination (Join-Path $CapRun ('PN4/'+$name+'.lean'))
        & $Python (Join-Path $Project 'tools/measure.py') ('logs/'+$name+'.json') $Lean '-o' ('build/PN4/'+$name+'.olean') ('PN4/'+$name+'.lean')
        if ($LASTEXITCODE -ne 0) { throw "Failed to link $name" }
    }
} finally {
    $env:LEAN_PATH=$previous
    Pop-Location
}

