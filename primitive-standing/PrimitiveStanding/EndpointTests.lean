import PrimitiveStanding.PrimitiveExports
import PrimitiveStanding.RealRank
import PrimitiveStanding.JointTests
import PrimitiveStanding.Tests
import PrimitiveStanding.SelectorObstruction
import PrimitiveStanding.SourceCorrespondence
import PrimitiveStanding.PhysicalOccupation

/-! Nonvacuity and rejection tests for the assembled chain. The licensing
model below shows that the explicitly imported interface is satisfiable;
it is not a claimed proof of the external SM role-formation theorems.
The permissive extension is deliberately an overapproximation of possible
receipts, not an asserted infinite-dimensional physical construction. -/
namespace PrimitiveStanding.EndpointTests
open JointArchitecture ClosedOccupation
noncomputable section

def testLicensing : InheritedLicensing.Interface where
  Role := InheritedLicensing.Work
  licenses r w sig := r = w ∧ sig = InheritedLicensing.signature w

theorem received : InheritedLicensing.Received testLicensing := fun w => ⟨w,rfl,rfl⟩

theorem imported_work_types_are_twenty_four : Fintype.card InheritedLicensing.Work = 24 := by
  decide +kernel

def noAdditional : Additional := fun _ _ => False
def permissive : Additional := fun _ _ => True

def positive : Certificate testLicensing received noAdditional 3 :=
  ClosedOccupation.positive testLicensing received noAdditional

theorem positive_has_physical_data : Nonempty
    (FiniteData testLicensing positive.Carrier positive.phase) := ⟨positive.physical⟩

theorem four_physically_received : Nonempty (PhysicalReceipt.Receipt testLicensing
    (completeComparison (Fin 4)) Tests.fourWitness) :=
  PhysicalReceipt.uniform testLicensing received _ (completeComparison_complete _) _

theorem four_no_closed : ¬Nonempty (Certificate testLicensing received noAdditional 4) := by
  intro h
  have hn := (closed_iff testLicensing received noAdditional 4).mp h
  norm_num at hn

theorem four_full_physical_union : ∀ x : Fin 4,
    LiveUnion testLicensing received noAdditional Tests.fourWitness x :=
  full_live_union testLicensing received noAdditional _ Tests.four_live

def infiniteWitness : PhaseQuotient ℕ Phase :=
  phaseClass (singleEdge (0 : ℕ) 1 (by decide) quarterTurn)

theorem infinite_live : Live infiniteWitness := by
  apply (live_iff_triangle _).mpr
  refine ⟨0,1,2,?_⟩
  simpa only [infiniteWitness,triangleReader_class,
    singleEdge_triangle (a := (0 : ℕ)) (b := 1) (c := 2) (by decide)]
    using quarterTurn_reversal_sensitive

theorem infinite_allowed_adequate : Adequate testLicensing permissive infiniteWitness :=
  ⟨infinite_live,Or.inr trivial⟩

theorem infinite_still_not_primitive : ¬PrimitiveExports.Primitive testLicensing permissive ℕ :=
  PrimitiveExports.no_infinite_primitive testLicensing received permissive ℕ

theorem infinite_full_union : ∀ x : ℕ,
    LiveUnion testLicensing received permissive infiniteWitness x :=
  full_live_union testLicensing received permissive _ infinite_live

theorem zero_not_witness_adequate :
    ¬Adequate testLicensing permissive (0 : PhaseQuotient (Fin 3) Phase) := by
  intro h
  simpa [Live] using h.1

theorem zero_parameter_physically_received : Nonempty (PhysicalReceipt.Receipt testLicensing
    (completeComparison (Fin 3)) (0 : PhaseQuotient (Fin 3) Phase)) :=
  PhysicalReceipt.uniform testLicensing received _ (completeComparison_complete _) _

def noOtherModels : SourceCorrespondence.OtherModels where
  Source _ := Empty
  incidence s := nomatch s
  comparison s := nomatch s
  admitted _ := False

def permissiveModels : SourceCorrespondence.OtherModels where
  Source I := PhaseQuotient I Phase
  incidence _ := completeComparison _
  comparison q := q
  admitted _ := True

theorem infinite_record_allowed : SourceCorrespondence.WitnessAdequate testLicensing
    permissiveModels infiniteWitness :=
  ⟨infinite_live,⟨SourceCorrespondence.Record.other infiniteWitness trivial
    (completeComparison_complete ℕ) rfl⟩⟩

def sparseModels : SourceCorrespondence.OtherModels where
  Source I := I → Fin 4
  incidence f := ⟨fun i j => Tests.sparseFourCycle.edge (f i) (f j),
    fun i => Tests.sparseFourCycle.loopless (f i),
    fun _ _ h => Tests.sparseFourCycle.symmetric h⟩
  comparison f := restrict f Tests.fourWitness
  admitted _ := True

theorem sparse_record_rejected : ¬(sparseModels.incidence (id : Fin 4 → Fin 4)).Complete :=
  Tests.sparse_cycle_not_complete

def sourcePositive : SourceCorrespondence.Certificate testLicensing received noOtherModels 3 :=
  SourceCorrespondence.positive testLicensing received noOtherModels

theorem source_closed_exact (n : ℕ) :
    Nonempty (SourceCorrespondence.Certificate testLicensing received noOtherModels n) ↔ n = 3 :=
  SourceCorrespondence.closed_iff testLicensing received noOtherModels n

theorem four_relabel_received (e : Equiv.Perm (Fin 4)) :
    Nonempty (PhysicalReceipt.Receipt testLicensing (completeComparison (Fin 4))
      (restrict e Tests.fourWitness)) :=
  PhysicalReceipt.uniform testLicensing received _ (completeComparison_complete _) _

theorem derived_real_rank : Module.finrank ℝ
    (PhaseQuotient (Role testLicensing received noAdditional) ℝ) = 1 :=
  RealRank.role_finrank testLicensing received noAdditional

end
end PrimitiveStanding.EndpointTests
