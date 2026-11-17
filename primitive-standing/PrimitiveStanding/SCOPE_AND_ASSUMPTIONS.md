# Scope and imported assumptions

This package proves a conditional endpoint for the manuscript's declared complete direct-comparison, homogeneous, constructional problem. Its mathematical proofs and constructed finite packet equations are distinct from the source interpretation of imported formation/license truths.

## Licensing interface

The actual declarations in `InheritedLicensing.lean` are:

```lean
structure Interface where
  Role : Type u
  licenses : Role → Work → (Shape Port × Shape Port) → Prop

def Received (K : Interface) : Prop :=
  ∀ w : Work, ∃ r : K.Role, K.licenses r w (signature w)
```

The five nominal sectors provide representation, charge, weak-chiral and mass-response requirements, followed by flavor route, boundary reconstruction, Higgs bridge and law-only Weinberg: 24 required signatures. These are not 24 generation positions, and K's source roles are not the derived generation role carrier.

The intended source truths come from SM-1 Definitions 6.5–6.7, SM-3 Definitions 5.1–5.9 and 6.1, SM-5 Sections 5–6 and 11, and PCR-5 Section 18. There is no production K linked to their actual certificate predicates and no theorem deriving Received from those certificates. An always-true one-role licensing model satisfies the interface in `SourceAuditTests`; it is explicitly unsourced. This demonstrates permissiveness, not physical formation.

For example SM-3 Definition 6.1, PDF p.13, requires:

```text
MCert(x) = RoleCl(x) ∧ RedInv(x) ∧ Lic(x)
           ∧ NoDesc(x) ∧ NoSel(x) ∧ MClose(x).
```

That conjunction is not independently encoded or discharged by this package's abstract licensing witness. No mass value, matrix entry or positive parameter point is advertised as its proof.

## Physical receiving interpretation

The declared receiving family has actual matrices, nominal carrier spaces, gauge homomorphisms, contractions, tensors, inverses, source maps, boundary functions and failure outcomes. `JointReceiver.all_equations` and `PhysicalReceipt.construct` prove their compatibility together. The actual phase quotient is retained; Dirac CP is connected to independent right-sector unitary actions by `DiracCP`.

`P0Reception.target` is the internal record-based interpretation. `SourceCorrespondence.adequate_iff` and `ManuscriptCertificate.certificateEquiv` prove internal equivalences, not equivalence to an independently formalized external P0 or SM certificate. The numerical additional-model instance stores a fully proved numerical receipt. Arbitrary `OtherModels.admitted` predicates do not automatically certify physical equations. Necessity is robust even over enlarged admission classes; positive existence uses an actual constructed receipt.

Constructional preassignments may have different existential receiving parameters on their image supports, as the manuscript explicitly permits following Theorem 3.9. This does not preserve every fixed numerical answer of a larger physical parent. Complete original-reader preservation is governed by the exact factorization/fibre criteria. The whole physical record is retained by the certificate translations and homogeneous role relabeling.

The following map records the original questions interpreted by the declared receiving family. It supports source review; it does not discharge the external-task identification boundary above.

| Manuscript question | Concrete formal interpretation |
|---|---|
| Representation, charge and weak types | `TypedReceiver`, `GaugeReceiver`, `PacketAlgebra`, `CentralKernel`: nominal carrier factors, actual gauge actions, normalized anomaly equations and the central action |
| Charged/neutral bridge contractions | `YukawaContractions`, `YukawaPacket`, `GaugeContractions`, `FullAttachments`, `AttachmentMeaning`: actual coefficient tensors, finite contractions and gauge invariants, included in the joint equations |
| Compatible nondegenerate charged response | `UniformResponse`, `SeparatedSpectrum`, `SharedMatrixPacket`, `HiggsBridge`, `MassDetails`: positive simple responses, square-root Yukawas, common Higgs fixation and inverse domains |
| Direct comparisons and intrinsic phase | `Comparison`, `IntrinsicProjectors`, `IntrinsicTransport`, `ReceiverQuestions`, `MatrixGeneration`, `PhysicalQuotient`: actual edge/rephasing quotient, direct pair/triangle traces and unitary transport |
| Source, propagation and readout | `NeutralResponse`, `CoherentBoundary`, `BoundaryInstrument`: a common neutral response, matrix-exponential kernel, real normalized readouts, actual domains and positive transfer on the specified interval |
| Nonremovable, reversal-sensitive use | `Live`, `PhysicalReceipt.reversal_sensitive_use`, `PhysicalQuotient.weakCP_iff_double_zero`: a live phase, a successful generated loop use and the distinction between ordinary nonzero and reversal-sensitive holonomy |
| Formation before empirical matching | `JointArchitecture.template`, `SelectorObstruction`: a whole minimal completion chosen independently of a candidate, its derived three-position carrier and the explicit selector obstruction |
| One packet and finite derived uses | `PhysicalSource`, `GeneratedUses`, `ReceiverInventory`, `WireReindex`: common-source overlap equations, finite grammar, domains/failures, append-only histories and actual wire isomorphisms |

`JointReceiver.all_equations` proves these properties together on one `PhysicalSource.Point`; `PhysicalReceipt.construct` retains them in a receipt. The source licenses the work-types through `Received`; the matrix equations do not establish that licensing premise.

## Domain and remaining work

- Complete direct comparison is an explicit substantive domain hypothesis. Sparse cycles can have different minimal support sizes.
- The boundary model is the declared coherent vacuum model and the use repertoire is the declared finite typed grammar. Neither arbitrary future continuations nor infinitary obligations are inferred.
- The full receipt is assembled for the chosen charged parameter family and separately for the displayed numerical point. The all-admissible-`a,c,d` full inventory/source/receipt is unassembled; generic spectral and CP components do not silently substitute for that assembly.
- External formation meanings, concrete additional-model admission, and an independently specified original physical task require source-specific interpretation. General reader, relation and macro-rule theorems are conditional where the manuscript states premises.
- No automatic count of UV singlets, terminal bearers, response modes, or arbitrary downstream inventories follows. No upstream Kernel/gravity necessity proof is claimed here.

The intended status is **ready for review as a conditional mathematical model, not an end-to-end physical mechanization**. See `FINAL_READINESS_AUDIT.md` for all 30 numbered source definitions/results and their precise qualifications.

Historical comments in the byte-preserved Lean sources may refer to `LEDGER.md`, research contracts, or the original larger `evidence/` directory. Those review records are not redistributed here. Their public source identities and qualifications are recorded in `SOURCES.md` and this document; they are not Lean imports or runtime dependencies.
