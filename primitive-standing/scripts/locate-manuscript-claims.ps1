$ErrorActionPreference = 'Stop'
$taskRoot = Split-Path $PSScriptRoot -Parent
Set-Location -LiteralPath $taskRoot
$taskSpecs = Get-Content PrimitiveStanding/evidence/final-claim-audit-spec.json -Raw | ConvertFrom-Json
$taskUnqualified = @{
  Capacity='Capacity'; ReversalCapacity='Capacity'; capacity_iff='Capacity'; reversal_capacity_iff='Capacity'
  MinimalLive='Supports'; minimal_live_iff_three='Supports'; deletion_minimal_iff_three='Supports'
  every_vertex_live_triangle='Supports'
}
$taskRows = foreach ($taskSpec in $taskSpecs) {
  $taskLocations = foreach ($taskDeclaration in $taskSpec.declarations) {
    $taskParts = $taskDeclaration.Substring('PrimitiveStanding.'.Length).Split('.')
    $taskStem = if ($taskParts.Count -eq 1) { $taskUnqualified[$taskParts[0]] } else { $taskParts[0] }
    $taskSourceFile = 'PrimitiveStanding/'+$taskStem+'.lean'
    $taskIdentifier = $taskParts[-1]
    $taskPattern = '^(?:@\[[^\]]+\]\s*)?(?:noncomputable\s+)?(?:def|abbrev|theorem|structure|inductive|lemma)\s+'
    $taskPattern += [regex]::Escape($taskIdentifier)+'\b'
    $taskMatches = @(Select-String -LiteralPath $taskSourceFile -CaseSensitive -Pattern $taskPattern)
    if ($taskMatches.Count -ne 1) { throw ('Declaration locator failed: '+$taskDeclaration) }
    [ordered]@{declaration=$taskDeclaration;path=$taskSourceFile;line=$taskMatches[0].LineNumber}
  }
  [ordered]@{
    claim=$taskSpec.claim;source=$taskSpec.source;source_line=$taskSpec.source_line
    status=$taskSpec.status;declarations=@($taskLocations)
  }
}
$taskResult = [ordered]@{
  controlling_sha256='dec4b1c23439d1de42a10dc7f0b664ef8eeeb3387c1e9fa5c11a6b1857a4540c'
  numbered_claims=@($taskRows | Where-Object { $_.claim -match '^\d+\.\d+$' }).Count
  entries=@($taskRows)
  note='Declaration locations checked; source correspondence statuses are human audit judgments, not automatic equivalence proofs'
}
if ($taskResult.numbered_claims -ne 30) { throw 'Numbered source coverage count mismatch' }
$taskOutput = Join-Path $taskRoot 'PrimitiveStanding/verification/manuscript-declaration-locators.json'
[IO.File]::WriteAllText($taskOutput,(($taskResult | ConvertTo-Json -Depth 7).Replace("`r`n","`n")+"`n"),
  (New-Object Text.UTF8Encoding($false)))
Write-Output 'Located all 30 numbered claims and 5 adjacent statements.'
