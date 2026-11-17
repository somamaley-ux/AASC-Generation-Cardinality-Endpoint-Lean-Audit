import PrimitiveStanding.JointReceiver
import PrimitiveStanding.InheritedLicensing
import PrimitiveStanding.PositiveMatrixReceiver

/-! Definition 2.1 / Theorems 4.2 and 5.1, in the declared coherent,
law-only receiving scope. External formation/license truth is explicit;
all displayed physical compatibility, quotient and use equations are
proved by the receiver. Neither count nor rank occurs in the receipt.

This is the finite construction theorem. Infinite occurrence carriers are
handled by the architecture theorem using finite supports, without an
assertion that all physical realizations are finite. -/
namespace PrimitiveStanding.PhysicalReceipt
open Matrix TypedReceiver PhysicalSource GeneratedUses TensorWires ComplexConjugate
noncomputable section
universe u v
variable (K : InheritedLicensing.Interface.{v})
variable {I : Type u} [Fintype I] [DecidableEq I]

structure Receipt (d : DirectComparison I) (q : PhaseQuotient I Phase) where
  point : Point I
  admitted : Admitted point
  retainedPhase : phaseClass point.edges = q
  originalLicenses : InheritedLicensing.Received K
  directComparison : d.Complete
  equations : JointReceiver.Equations point

/-- A substantive direct-comparison hypothesis and genuinely external
formation licenses are the only supplied premises. Every receiving
equation is discharged on the same constructed parameter point. -/
def construct [Nonempty I] (licenses : InheritedLicensing.Received K)
    (d : DirectComparison I) (hd : d.Complete) (q : PhaseQuotient I Phase) : Receipt K d q := by
  let H := JointReceiver.uniform_receipt q
  let p := Classical.choose H
  have hs := Classical.choose_spec H
  exact ⟨p,hs.2.1,hs.1,licenses,hd,hs.2.2⟩

theorem uniform [Nonempty I] (licenses : InheritedLicensing.Received K)
    (d : DirectComparison I) (hd : d.Complete) (q : PhaseQuotient I Phase) :
    Nonempty (Receipt K d q) := ⟨construct K licenses d hd q⟩

theorem pair_answer {d : DirectComparison I} {q : PhaseQuotient I Phase}
    (r : Receipt K d q) (i j : I) (hij : d.edge i j) :
    eval (ReceiverInventory.Space I) (PhysicalSource.inventory r.point)
      (ReceiverQuestions.pair (.position i) (.position j)) = some (fun _ _ => (1 : ℂ)) :=
  ReceiverQuestions.pair_eval r.point i j
    ((DirectComparison.complete_normal_form I d r.directComparison i j).mp hij)

theorem loop_answer {d : DirectComparison I} {q : PhaseQuotient I Phase}
    (r : Receipt K d q) (i j k : I) (hd : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    eval (ReceiverInventory.Space I) (PhysicalSource.inventory r.point)
      (ReceiverQuestions.loop (.position i) (.position j) (.position k)) =
      some (fun _ _ => UniformResponse.phaseExp (triangleReader i j k q)) := by
  rw [ReceiverQuestions.loop_eval r.point i j k hd,r.retainedPhase]

/-- Nonvacuous Omega is an actual successful use of this physical packet;
its reversal-sensitive outcome is derived from the retained live class. -/
theorem reversal_sensitive_use {d : DirectComparison I} {q : PhaseQuotient I Phase}
    (r : Receipt K d q) (hq : Live q) :
    ∃ i j k : I, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
      eval (ReceiverInventory.Space I) (PhysicalSource.inventory r.point)
        (ReceiverQuestions.loop (.position i) (.position j) (.position k)) =
        some (fun _ _ => UniformResponse.phaseExp (triangleReader i j k q)) ∧
      UniformResponse.phaseExp (triangleReader i j k q) ≠
        conj (UniformResponse.phaseExp (triangleReader i j k q)) := by
  obtain ⟨i,j,k,ht⟩ := (live_iff_triangle q).mp hq
  have hd := live_reader_distinct q ht
  refine ⟨i,j,k,hd,loop_answer K r i j k hd,?_⟩
  intro he
  rw [←UniformResponse.phaseExp_neg] at he
  have hn := UniformResponse.phaseExp_injective he
  apply ht
  calc
    triangleReader i j k q + triangleReader i j k q =
        -triangleReader i j k q + triangleReader i j k q := congrArg (· + triangleReader i j k q) hn
    _ = 0 := neg_add_cancel _

theorem boundary_answer {d : DirectComparison I} {q : PhaseQuotient I Phase}
    (r : Receipt K d q) (ℓ E : ℝ) (hE : 0 < E) (i j : Copy .leptonLeft I) :
    eval (ReceiverInventory.Space I) (PhysicalSource.inventory r.point)
      (ReceiverQuestions.boundary ℓ E i j) = some (fun _ _ =>
        CoherentBoundary.readout (CoherentBoundary.propagationTime r.point.mu ℓ E) i j) :=
  ReceiverQuestions.boundary_eval r.point r.admitted ℓ E hE i j

theorem same_source {d : DirectComparison I} {q : PhaseQuotient I Phase} (r : Receipt K d q) :
    Nonempty ((PhysicalSource.diagram (I := I)).Realization (PhysicalSource.values r.point)) :=
  ⟨PhysicalSource.realize r.point r.admitted⟩

/-- Every finite expression, including actual partial inverse and recorded
failure, is evaluated in this receipt's one inventory. -/
theorem generated_use {d : DirectComparison I} {q : PhaseQuotient I Phase}
    (r : Receipt K d q)
    (U : ∀ s : ReceiverInventory.Port, Matrix.unitaryGroup (ReceiverInventory.Space I s) ℂ)
    {a b} (e : Use (ReceiverInventory.Generator I) a b) :
    eval (ReceiverInventory.Space I)
      (transport (ReceiverInventory.Space I) U (PhysicalSource.inventory r.point)) e =
    (eval (ReceiverInventory.Space I) (PhysicalSource.inventory r.point) e).map
      (MatrixTransport.act (frame (ReceiverInventory.Space I) U a)
        (frame (ReceiverInventory.Space I) U b)) :=
  ReceiverInventory.finite_use_receipt r.point.edges r.point.v r.point.mu U e

end
end PrimitiveStanding.PhysicalReceipt
