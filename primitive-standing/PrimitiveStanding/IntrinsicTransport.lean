import PrimitiveStanding.IntrinsicProjectors
import PrimitiveStanding.MatrixTransport

/-! Proposition 4.3's intrinsic inventory under an arbitrary simultaneous
unitary basis change. Exhaustion is transported from the proved diagonal
inventory; no projection is selected by a coordinate-entry condition. -/
namespace PrimitiveStanding.IntrinsicTransport
open Matrix MatrixTransport
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def Inventory (A : Matrix I I ℂ) := {P : Matrix I I ℂ //
  P.IsHermitian ∧ P*P = P ∧ P.rank = 1 ∧ Commute P A}

theorem rank_act (U V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) :
    (act U V M).rank = M.rank := by
  have hle (U V : Matrix.unitaryGroup I ℂ) (M : Matrix I I ℂ) : (act U V M).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  apply le_antisymm (hle U V M)
  simpa only [act_cancel] using hle (star U) (star V) (act U V M)

def transport (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ) (P : Inventory A) :
    Inventory (act U U A) := by
  refine ⟨act U U P.val,?_,?_,?_,?_⟩
  · change (act U U P.val).conjTranspose = act U U P.val
    rw [act_adjoint,P.property.1]
  · rw [←act_comp,P.property.2.1]
  · rw [rank_act,P.property.2.2.1]
  · change act U U P.val * act U U A = act U U A * act U U P.val
    rw [←act_comp,←act_comp]
    exact congrArg (act U U) P.property.2.2.2.eq

def basisEquiv (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ) :
    Inventory A ≃ Inventory (act U U A) where
  toFun := transport U A
  invFun Q := ⟨act (star U) (star U) Q.val,by
    have h := (transport (star U) (act U U A) Q).property
    simpa only [act_cancel] using h⟩
  left_inv P := Subtype.ext (act_cancel U U P.val)
  right_inv Q := by
    apply Subtype.ext
    simpa only [star_star] using act_cancel (star U) (star U) Q.val

def transformedInventoryEquiv (a : I → ℂ) (ha : Function.Injective a)
    (U : Matrix.unitaryGroup I ℂ) : I ≃ Inventory (act U U (Matrix.diagonal a)) :=
  (IntrinsicProjectors.inventoryEquiv a ha).trans (basisEquiv U _)

theorem resolution_under_basis {R : Type*} [Fintype R]
    (U : Matrix.unitaryGroup I ℂ) (P : R → Matrix I I ℂ) (hP : ∑ r, P r = 1) :
    ∑ r, act U U (P r) = 1 := by
  simp only [act]
  rw [←Finset.sum_mul,←Finset.mul_sum,hP,Matrix.mul_one,mul_adjoint]

end
end PrimitiveStanding.IntrinsicTransport
