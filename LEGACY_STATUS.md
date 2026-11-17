# Superseded generation-cardinality archive

**The legacy generation-cardinality endpoint is superseded.** Start with the [current construction](README.md) and its [scope audit](primitive-standing/PrimitiveStanding/SCOPE_AND_ASSUMPTIONS.md).

In the old version, `GenerationCardinality/Arena.lean:63` defines:

```lean
def ClosedGenCert (n : Nat) : Prop := n = 3
```

An equivalence using that definition is not an independent derivation of three generations. Other old certificate properties are supplied as fields. The current `PrimitiveStanding` library constructs the quotient/support/packet/template/occupation chain instead and derives its conditional exact-three result before rank one. It imports no legacy certificate definitions.

The old `GenerationCardinality/`, `SM1/` through `SM6/`, `MaleyLean`/`Main` surface, `papers/`, `Checks/`, and old audit scripts and inventories are retained as historical archive material. They are not registered by the current root Lake configuration. Historical claims such as "A+ audit archive" and the old theorem inventory describe that superseded snapshot, not the current manuscript's independently verified coverage.

The exact old release remains available at tag [v0.1.0](https://github.com/somamaley-ux/AASC-Standard-Model-Carrier-Exhaustion-Generation-Cardinality/releases/tag/v0.1.0), commit `96858ce40ea5640a7570d9b2eddbee3b478be1dc`, with its original build configuration and assets. Check out that tag in a separate directory to reproduce the old archive. The tag, release assets and Git history are preserved; no force push or replacement release is part of this update.

The replacement is also qualified: inherited licensing remains abstract, its upstream certificate interpretation is missing, P0/certificate equivalences have internal record semantics, and the full all-admissible charged-parameter receipt remains unassembled. Superseded does not mean that the new construction proves the entire physical or upstream corpus.
