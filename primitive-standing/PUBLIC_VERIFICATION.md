# Public snapshot verification

This standalone package preserves all 86 Lean source files byte for byte from the clean verified source snapshot. Its packaging and public documentation are additive to the existing archive. No existing release file is replaced.

Lean: `leanprover/lean4:v4.28.0`. Mathlib: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Every dependency commit is recorded in `lake-manifest.json` and checked by the verifier.

Verification completed at **2026-11-17T02:50:11.4219952Z**. The public package's clean build passed with **3,318 Lake jobs**; all **nine direct regression suites** passed. Its all-declaration axiom audit passed for **3,142 project declarations**, permitting only `propext`, `Classical.choice`, and `Quot.sound`. The injected forbidden axiom was rejected as required. Dependency pins, import coverage, source checks and all 30 numbered-claim locators passed.

The standalone clean verification result is recorded in [result.json](PrimitiveStanding/verification/result.json). [Source hashes](PrimitiveStanding/verification/source-hash-check.json) compare the proof sources with the prepublication clean source verification. [Declaration locators](PrimitiveStanding/verification/manuscript-declaration-locators.json) cover all 30 numbered manuscript definitions/results and five adjacent statements. Raw logs are generated locally and excluded from publication.

The checks build all sources, run nine regression suites, inspect exact types and transitive dependencies, audit every project declaration against `propext`, `Classical.choice`, and `Quot.sound`, and confirm that an injected forbidden axiom is rejected. They also check dependency pins, import coverage, source hashes and forbidden proof escapes/legacy imports. Tests include constructed positive witnesses, negative cases, relabeling, infinite candidates, sparse comparison rejection, and explicit unsourced-license countermodels.

These are proof and regression checks, not certification of the physical meaning or truth of theorem arguments. Formation/licensing remains a source-cited abstract premise; no production upstream SM certificate interpretation is instantiated. P0 and certificate translations have internal record semantics. The full receipt for every admissible charged parameter choice remains unassembled. This is a conditional manuscript model, **not an end-to-end physical mechanization**. See the [scope](PrimitiveStanding/SCOPE_AND_ASSUMPTIONS.md) and [claim audit](PrimitiveStanding/FINAL_READINESS_AUDIT.md).

Reproduce from this directory without changing the manifest:

```powershell
lake exe cache get
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/check-primitive-standing.ps1 -Clean
```

The first command is an optional dependency-cache download. The second is the proof verification. A clean build removes only this package's build output; external reference manuscripts are not build inputs.
