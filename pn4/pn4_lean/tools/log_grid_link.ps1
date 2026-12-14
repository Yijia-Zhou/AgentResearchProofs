param(
    [Parameter(Mandatory=$true)][string]$GridRun,
    [string]$Project = (Split-Path -Parent $PSScriptRoot),
    [string]$Lean = (Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean.exe'),
    [string]$Python = '[local path]',
    [string]$Packages = (Join-Path $Project '.lake/packages')
)
$ErrorActionPreference = 'Stop'
$Project = (Resolve-Path -LiteralPath $Project).Path
$GridRun = (Resolve-Path -LiteralPath $GridRun).Path
$Lean = (Resolve-Path -LiteralPath $Lean).Path
$Packages = (Resolve-Path -LiteralPath $Packages).Path
$receipt = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $GridRun 'receipt.json') | ConvertFrom-Json
if ($receipt.checked_blocks -ne 128) { throw 'The complete clean weight run is required' }
foreach ($prop in $receipt.sources_sha256.PSObject.Properties) {
    $current = Get-FileHash -Algorithm SHA256 -LiteralPath (Join-Path $Project ('PN4/'+$prop.Name))
    if ($current.Hash -ne $prop.Value) { throw "Source mismatch for $($prop.Name)" }
}
$paths = @((Join-Path $GridRun 'build'))
$manifest = Get-Content -Raw -Encoding UTF8 -LiteralPath (Join-Path $Project 'lake-manifest.json') | ConvertFrom-Json
$paths += ($manifest.packages | ForEach-Object {
    Join-Path (Join-Path $Packages $_.name) '.lake/build/lib/lean'
})
$previous = $env:LEAN_PATH
$previousThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $GridRun
try {
    $env:LEAN_PATH=$paths -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS='1'
    & $Python (Join-Path $Project 'tools/stage_math_cache.py') $Project (Join-Path $GridRun 'build') PN4.CertificateLog PN4.EqualityChecker --lean $Lean
    if ($LASTEXITCODE -ne 0) { throw 'Failed to stage the mathematical prerequisites' }
    $links = @(0..7 | ForEach-Object { 'LogGridGroup'+$_ })
    $links += @('LogGridLookup','LogGridSpec','LogGridTable','LogGridStrict')
    foreach ($name in $links) {
        Copy-Item -LiteralPath (Join-Path $Project ('PN4/'+$name+'.lean')) -Destination (Join-Path $GridRun ('PN4/'+$name+'.lean'))
        & $Python (Join-Path $Project 'tools/measure.py') ('logs/'+$name+'.json') $Lean '-j' '1' '-o' ('build/PN4/'+$name+'.olean') ('PN4/'+$name+'.lean')
        if ($LASTEXITCODE -ne 0) { throw "Failed to link $name" }
    }
} finally {
    $env:LEAN_PATH=$previous
    $env:LEAN_NUM_THREADS=$previousThreads
    Pop-Location
}

