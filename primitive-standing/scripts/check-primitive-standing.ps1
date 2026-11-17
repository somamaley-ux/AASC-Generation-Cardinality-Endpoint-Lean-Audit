param([switch]$Clean)
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = New-Object Text.UTF8Encoding($false)
$OutputEncoding = [Console]::OutputEncoding
$root = Split-Path $PSScriptRoot -Parent
Set-Location -LiteralPath $root
$report = Join-Path $root 'PrimitiveStanding\verification'
New-Item -ItemType Directory -Force -Path $report | Out-Null
function Write-Report([string]$name,$lines) {
  $body = (($lines | ForEach-Object { [string]$_ }) -join "`n") + "`n"
  $body = $body.Replace("`r`n","`n")
  [IO.File]::WriteAllText((Join-Path $report $name),$body,(New-Object Text.UTF8Encoding($false)))
}
function Run-LeanStep([string]$name,[string[]]$arguments) {
  $savedPreference = $ErrorActionPreference
  $ErrorActionPreference = 'Continue'
  $output = & lake @arguments 2>&1
  $exitCode = $LASTEXITCODE
  $ErrorActionPreference = $savedPreference
  Write-Report ($name+'.log') $output
  if ($exitCode -ne 0) { $output | Write-Output; throw ($name+' failed: '+$exitCode) }
  Write-Output ($name+': PASS')
}
$toolchain = (Get-Content lean-toolchain -Raw).Trim()
if ($toolchain -ne 'leanprover/lean4:v4.28.0') { throw 'Unexpected Lean toolchain' }
$manifest = Get-Content lake-manifest.json -Raw | ConvertFrom-Json
foreach ($p in $manifest.packages) {
  $actual = (& git -C (Join-Path '.lake\packages' $p.name) rev-parse HEAD).Trim()
  if ($LASTEXITCODE -ne 0 -or $actual -ne $p.rev) { throw ('Pin mismatch: '+$p.name) }
  $dirty = & git -C (Join-Path '.lake\packages' $p.name) status --porcelain --untracked-files=no
  if ($dirty) { throw ('Modified dependency: '+$p.name) }
}
if ($Clean) {
  $buildTarget = [IO.Path]::GetFullPath((Join-Path $root '.lake\build'))
  if (-not $buildTarget.StartsWith($root+[IO.Path]::DirectorySeparatorChar,[StringComparison]::OrdinalIgnoreCase)) {
    throw 'Root build directory escaped the isolated repository'
  }
  if ((Test-Path -LiteralPath $buildTarget) -and
      ((Get-Item -LiteralPath $buildTarget).Attributes -band [IO.FileAttributes]::ReparsePoint)) {
    throw 'Root build directory is a reparse point; inspect before cleaning'
  }
  Run-LeanStep 'clean' @('clean','AASCGenerationCardinalityEndpointLeanAudit')
}
Run-LeanStep 'build' @('build','PrimitiveStanding','PrimitiveStanding.Tests','PrimitiveStanding.PhysicalTests','PrimitiveStanding.JointTests','PrimitiveStanding.EndpointTests','PrimitiveStanding.WireTests','PrimitiveStanding.GeneralManuscriptTests','PrimitiveStanding.NumericalTests','PrimitiveStanding.AuxiliaryTests','PrimitiveStanding.SourceAuditTests','PrimitiveStanding.Audit')
Run-LeanStep 'types-and-axioms' @('env','lean','PrimitiveStanding/Audit.lean')
Run-LeanStep 'regressions' @('env','lean','PrimitiveStanding/Tests.lean')
Run-LeanStep 'physical-regressions' @('env','lean','PrimitiveStanding/PhysicalTests.lean')
Run-LeanStep 'joint-regressions' @('env','lean','PrimitiveStanding/JointTests.lean')
Run-LeanStep 'endpoint-regressions' @('env','lean','PrimitiveStanding/EndpointTests.lean')
Run-LeanStep 'wire-regressions' @('env','lean','PrimitiveStanding/WireTests.lean')
Run-LeanStep 'general-manuscript-regressions' @('env','lean','PrimitiveStanding/GeneralManuscriptTests.lean')
Run-LeanStep 'numerical-regressions' @('env','lean','PrimitiveStanding/NumericalTests.lean')
Run-LeanStep 'auxiliary-regressions' @('env','lean','PrimitiveStanding/AuxiliaryTests.lean')
Run-LeanStep 'source-audit-regressions' @('env','lean','PrimitiveStanding/SourceAuditTests.lean')
$sources = @(Get-ChildItem -LiteralPath 'PrimitiveStanding' -File -Filter '*.lean') + @(Get-Item 'PrimitiveStanding.lean')
# Every source must be explicitly loaded into the audit environment.
$auditImports = @((Get-Content PrimitiveStanding.lean) + (Get-Content PrimitiveStanding\Audit.lean) |
  Select-String -Pattern '^import\s+(PrimitiveStanding(?:\.\w+)?)$' |
  ForEach-Object { $_.Matches[0].Groups[1].Value })
foreach ($source in $sources) {
  if ($source.Name -eq 'Audit.lean') { continue }
  $moduleName = if ($source.DirectoryName -eq $root) { 'PrimitiveStanding' } else { 'PrimitiveStanding.'+$source.BaseName }
  if ($auditImports -notcontains $moduleName) { throw ('Source omitted from audit imports: '+$moduleName) }
}
$hits = @()
foreach ($source in $sources) {
  $code = [regex]::Replace((Get-Content -LiteralPath $source.FullName -Raw),'(?s)/-.*?-/|--[^\r\n]*','')
  if ($code -match '(?m)^\s*(axiom|unsafe)\b|\b(sorry|admit|native_decide)\b') { $hits += $source.FullName }
}
if ($hits) { $hits | Write-Output; throw 'Forbidden source token; inspect before acceptance' }
$imports = $sources | Select-String -Pattern '^import\s+(GenerationCardinality|SM[1-6]|MaleyLean|AASC)'
if ($imports) { throw 'New layer imports legacy or unchecked AASC machinery' }
# A negative audit probe must be rejected by the same Lean command.
$tmp = Join-Path $root 'tmp'
New-Item -ItemType Directory -Force -Path $tmp | Out-Null
$probe = Join-Path $tmp 'forbidden-axiom-probe.lean'
$probeText = @'
import PrimitiveStanding.Audit
axiom PrimitiveStanding.ForbiddenAuditProbe : False
#audit_primitive
'@
[IO.File]::WriteAllText($probe,$probeText,(New-Object Text.UTF8Encoding($false)))
$ErrorActionPreference = 'Continue'
$negative = & lake env lean $probe 2>&1
$negativeExit = $LASTEXITCODE
$ErrorActionPreference = 'Stop'
Write-Report 'negative-axiom-probe.log' $negative
if ($negativeExit -eq 0 -or -not ($negative -match 'Disallowed axiom.*ForbiddenAuditProbe')) {
  throw 'Axiom probe was not correctly rejected'
}
$hashes = $sources | Get-FileHash -Algorithm SHA256 | ForEach-Object {
  [ordered]@{ path=$_.Path.Substring($root.Length+1); sha256=$_.Hash.ToLower() }
}
& (Join-Path $PSScriptRoot 'locate-manuscript-claims.ps1')
$result = [ordered]@{
  utc=(Get-Date).ToUniversalTime().ToString('o'); clean=[bool]$Clean; toolchain=$toolchain
  mathlib=($manifest.packages | Where-Object name -eq 'mathlib').rev
  build='pass'; regressions='pass'; pins='pass'; axiom_allowlist='pass'
  negative_axiom_probe='rejected as required'; legacy_imports='none'; source_hashes=$hashes
  regression_suites=9; numbered_source_claims=30; full_manuscript_mechanization_claimed=$false
  manuscript_endpoint='conditional manuscript-clause endpoint and constructed physical model; external licensing/original-task interpretation and all-parameter full-receipt boundary: see FINAL_READINESS_AUDIT.md'
} | ConvertTo-Json -Depth 6
Write-Report 'result.json' $result
Write-Output 'Verification complete. Consult README.md and PrimitiveStanding/FINAL_READINESS_AUDIT.md for exact imported hypotheses and scope.'
