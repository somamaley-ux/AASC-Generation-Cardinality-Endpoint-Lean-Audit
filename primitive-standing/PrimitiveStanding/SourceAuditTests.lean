import PrimitiveStanding.CoefficientTransport
import PrimitiveStanding.LoopReaders
import PrimitiveStanding.UseProfileDescent
import PrimitiveStanding.ReceivingScope
import PrimitiveStanding.DiracCP

/-! Tests of newly exposed source boundaries: count is not a whole-use
profile; compression need not preserve two-step responses; a current CP
point need not be live. The dummy license below is deliberately UNSOURCED:
it demonstrates interface permissiveness, not an SM formation theorem. -/
namespace PrimitiveStanding.SourceAuditTests
noncomputable section
open scoped MatrixOrder ComplexOrder

def unsourcedLicense : InheritedLicensing.Interface where
  Role := Unit
  licenses _ _ _ := True

theorem unsourced_received : InheritedLicensing.Received unsourcedLicense := fun _ => ⟨(),trivial⟩

theorem unsourced_role_count : Nat.card unsourcedLicense.Role = 1 := by
  simp [unsourcedLicense]

theorem unsourced_interface_still_derives_three :
    Nat.card (JointArchitecture.Role unsourcedLicense unsourced_received (fun _ _ => False)) = 3 :=
  JointArchitecture.template_card _ _ _

theorem current_zero_is_received :
    Nonempty (PhysicalReceipt.Receipt unsourcedLicense (completeComparison (Fin 3)) phaseWitness) ∧
    Nonempty (PhysicalReceipt.Receipt unsourcedLicense (completeComparison (Fin 3)) 0) ∧
    ¬Live (0 : PhaseQuotient (Fin 3) Phase) :=
  ReceivingScope.zero_current_received unsourcedLicense unsourced_received phaseWitness phaseWitness_live

theorem zero_yukawa_cp : DiracCP.YukawaCP (CFC.sqrt (SharedMatrixPacket.A (I := Fin 3)))
    (UniformResponse.yukawa (0 : Cochain (Fin 3) Phase) UniformResponse.chosenDiagonal) := by
  apply (DiracCP.uniform_yukawa_cp _).mpr
  simp only [map_zero,add_zero]

theorem numerical_yukawa_not_cp :
    ¬DiracCP.YukawaCP (CFC.sqrt PacketAlgebra.A) (CFC.sqrt PacketAlgebra.B) :=
  DiracCP.numerical_yukawa_cp_violated

def fourEdges : Cochain (Fin 4) ℤ := singleEdge 0 1 (by decide) 1

theorem four_vertex_loop : LoopReaders.reader 0 [1,2,3] (phaseClass fourEdges) = 1 := by
  change fourEdges.val 0 1 + (fourEdges.val 1 2 + (fourEdges.val 2 3 + fourEdges.val 3 0)) = 1
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  simp [fourEdges,singleEdge,h20,h21,h30,h31]

theorem circle_reader_is_actual_phase :
    ((Additive.toMul (triangleReader 0 1 2
      (CoefficientTransport.circleQuotient (Fin 3) phaseWitness)) : Circle) : ℂ) = Complex.I := by
  rw [CoefficientTransport.physical_reader]
  change UniformResponse.phaseExp (triangle 0 1 2 (singleEdge 0 1 (by decide) quarterTurn)) = _
  rw [singleEdge_triangle (by decide)]
  exact PositiveMatrixReceiver.quarter_response

def allReceipts : Unit → Bool → Prop := fun _ _ => True
def original : Unit → Bool → Bool := fun _ b => b

theorem count_does_not_supply_profile :
    (∃ h : ReaderDescent.Admitted allReceipts → ℕ,
      ReaderDescent.Conserves allReceipts (fun _ => 3) h) ∧
    ¬∃ h : ReaderDescent.Admitted allReceipts → UseProfileDescent.Profile original,
      ReaderDescent.Conserves allReceipts (UseProfileDescent.profile original) h := by
  refine ⟨⟨fun _ => 3,fun _ _ _ => rfl⟩,?_⟩
  intro h
  have hf := (UseProfileDescent.profile_descent_iff allReceipts original).mp h
  have impossible : true = false := hf () () true false trivial trivial
  cases impossible

def P : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]
def H : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

theorem compression_loses_two_step_response : P*H^2*P ≠ (P*H*P)^2 := by
  intro h
  have he := congrFun (congrFun h 0) 0
  norm_num [P,H,pow_two,Matrix.mul_apply,Fin.sum_univ_succ] at he
end
end PrimitiveStanding.SourceAuditTests
