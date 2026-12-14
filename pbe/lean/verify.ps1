[CmdletBinding()]
param([switch]$FetchCache)
$ErrorActionPreference = 'Stop'
# Keep the checks compatible with Windows PowerShell 5.1 and PowerShell 7.
$oldPath = $env:Path
$oldEncoding = [Console]::OutputEncoding
$oldNativePreference = $PSNativeCommandUseErrorActionPreference
$PSNativeCommandUseErrorActionPreference = $false
$log = Join-Path $PSScriptRoot 'verify.log'
$utf8 = New-Object System.Text.UTF8Encoding($false)

function Write-Record([string]$Line) {
    [IO.File]::AppendAllText($log, $Line + [Environment]::NewLine, $utf8)
    Write-Host $Line
}

function Invoke-Checked([string]$Command, [string[]]$Arguments) {
    Write-Record ("> $Command " + ($Arguments -join ' '))
    # Windows PowerShell may wrap redirected stderr in ErrorRecord objects.
    $ErrorActionPreference = 'Continue'
    $output = @(& $Command @Arguments 2>&1)
    $code = $LASTEXITCODE
    $ErrorActionPreference = 'Stop'
    foreach ($line in $output) { Write-Record ([string]$line) }
    Write-Record "exit=$code"
    if ($code -ne 0) { exit $code }
    return ($output -join [Environment]::NewLine)
}

Push-Location -LiteralPath $PSScriptRoot
try {
    [Console]::OutputEncoding = $utf8
    [IO.File]::WriteAllText($log, '', $utf8)
    Write-Record ('Project ' + $PSScriptRoot)
    $elanBin = Join-Path $env:USERPROFILE '.elan\bin'
    if (Test-Path -LiteralPath (Join-Path $elanBin 'lake.exe')) {
        $env:Path = "$elanBin;$oldPath"
    }
    foreach ($name in 'lean','lake') {
        Write-Record ((Get-Command $name -CommandType Application).Source)
        $null = Invoke-Checked $name @('--version')
    }
    if (Get-Command 'elan' -CommandType Application -ErrorAction SilentlyContinue) {
        $null = Invoke-Checked 'elan' @('show')
    }
    if ($FetchCache) { $null = Invoke-Checked 'lake' @('exe','cache','get') }
    $null = Invoke-Checked 'lake' @('build')
    $audit = Invoke-Checked 'lake' @('env','lean','Audit.lean')
    foreach ($theorem in 'PBE.qSpec_eq_checkers','PBE.qSpec_zero') {
        $pattern = "'" + [regex]::Escape($theorem) + "' depends on axioms:\s*\[([^\]]*)\]"
        $m = [regex]::Match($audit, $pattern)
        if (!$m.Success) { throw "Missing axiom report for $theorem" }
        foreach ($axiom in ($m.Groups[1].Value -split ',')) {
            if ($axiom.Trim() -notin @('propext','Classical.choice','Quot.sound')) {
                throw "Unexpected axiom for $theorem ($axiom)"
            }
        }
    }
    Write-Record 'PASS'
} finally {
    Pop-Location
    $env:Path = $oldPath
    [Console]::OutputEncoding = $oldEncoding
    $PSNativeCommandUseErrorActionPreference = $oldNativePreference
}
