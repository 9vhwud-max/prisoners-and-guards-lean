# Run from PowerShell: ./scripts/verify.ps1
$ErrorActionPreference = 'Stop'
$previousPath = $env:PATH
Push-Location (Split-Path -Parent $PSScriptRoot)
try {
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        $bin = Join-Path $HOME '.elan/bin'
        if (-not (Test-Path -LiteralPath $bin)) { throw 'Install elan first.' }
        $env:PATH = $bin + [IO.Path]::PathSeparator + $env:PATH
    }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }
    $audit = & lake env lean scripts/Audit.lean
    $audit | Write-Output
    if ($LASTEXITCODE -ne 0 -or $audit -match 'sorryAx') { throw 'Lean audit failed.' }
    & python scripts/verify.py
    if ($LASTEXITCODE -ne 0) { throw 'Strip check failed.' }
    & python scripts/count_six.py
    if ($LASTEXITCODE -ne 0) { throw 'Six-row census check failed.' }
} finally {
    $env:PATH = $previousPath
    Pop-Location
}
