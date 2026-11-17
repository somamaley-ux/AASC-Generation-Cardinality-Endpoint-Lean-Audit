import PrimitiveStanding.TypedReceiver
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual source/target actions for the operations in Proposition 4.5,
PDF p.17, source hash dec4b1c23439d1de42a10dc7f0b664ef8eeeb3387c1e9fa5c11a6b1857a4540c.
The exact Companion contract and AASC standing-transport module were inspected.
These are matrix identities, not supplied covariance fields in a certificate. -/
namespace PrimitiveStanding.MatrixTransport
open Matrix ComplexConjugate
open scoped Kronecker
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def act (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : Matrix A B ℂ :=
  (U : Matrix A A ℂ) * M * (V : Matrix B B ℂ).conjTranspose

theorem mul_adjoint (U : Matrix.unitaryGroup A ℂ) :
    (U : Matrix A A ℂ) * (U : Matrix A A ℂ).conjTranspose = 1 := Unitary.coe_mul_star_self U

theorem adjoint_mul (U : Matrix.unitaryGroup A ℂ) :
    (U : Matrix A A ℂ).conjTranspose * U = 1 := Unitary.coe_star_mul_self U

theorem act_comp (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (W : Matrix.unitaryGroup C ℂ) (M : Matrix A B ℂ) (N : Matrix B C ℂ) :
    act U W (M*N) = act U V M * act V W N := by
  simp only [act,Matrix.mul_assoc]
  have h : (V : Matrix B B ℂ).conjTranspose * V = 1 := Unitary.coe_star_mul_self V
  simp only [← Matrix.mul_assoc (V : Matrix B B ℂ).conjTranspose (V : Matrix B B ℂ),
    h,Matrix.one_mul]

theorem act_adjoint (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : (act U V M).conjTranspose = act V U M.conjTranspose := by
  simp only [act,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem act_identity (U : Matrix.unitaryGroup A ℂ) : act U U (1 : Matrix A A ℂ) = 1 := by
  simp only [act,Matrix.mul_one,mul_adjoint]

theorem act_trace (U : Matrix.unitaryGroup A ℂ) (M : Matrix A A ℂ) :
    Matrix.trace (act U U M) = Matrix.trace M := by
  unfold act
  rw [Matrix.trace_mul_cycle,adjoint_mul,Matrix.one_mul]

theorem act_cancel (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : act (star U) (star V) (act U V M) = M := by
  unfold act
  simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  change (U : Matrix A A ℂ).conjTranspose *
    ((U : Matrix A A ℂ) * M * (V : Matrix B B ℂ).conjTranspose) * (V : Matrix B B ℂ) = M
  calc
    _ = ((U : Matrix A A ℂ).conjTranspose * (U : Matrix A A ℂ)) * M *
        ((V : Matrix B B ℂ).conjTranspose * (V : Matrix B B ℂ)) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [adjoint_mul,adjoint_mul,Matrix.one_mul,Matrix.mul_one]

theorem act_uncancel (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : act U V (act (star U) (star V) M) = M := by
  simpa only [star_star] using act_cancel (star U) (star V) M

theorem act_injective (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) :
    Function.Injective (act U V) := by
  intro M N h
  have hh := congrArg (act (star U) (star V)) h
  simpa only [act_cancel] using hh

/-- Invertibility between nominally different source and target spaces is
an actual two-sided equation, rather than an equal-dimension assertion. -/
def InvertibleMap (M : Matrix A B ℂ) : Prop :=
  ∃ N : Matrix B A ℂ, M*N = 1 ∧ N*M = 1

theorem inverse_unique {M : Matrix A B ℂ} {N P : Matrix B A ℂ}
    (hN : M*N = 1 ∧ N*M = 1) (hP : M*P = 1 ∧ P*M = 1) : N = P := by
  calc
    N = N * (M*P) := by rw [hP.1,Matrix.mul_one]
    _ = (N*M)*P := (Matrix.mul_assoc _ _ _).symm
    _ = P := by rw [hN.2,Matrix.one_mul]

def inverse (M : Matrix A B ℂ) : Option (Matrix B A ℂ) := by
  classical
  exact if h : InvertibleMap M then some (Classical.choose h) else none

theorem invertible_act_iff (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : InvertibleMap (act U V M) ↔ InvertibleMap M := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨act (star V) (star U) N,?_,?_⟩
    · apply act_injective U U
      rw [act_comp U V U]
      rw [act_uncancel,hN.1,act_identity]
    · apply act_injective V V
      rw [act_comp V U V]
      rw [act_uncancel,hN.2,act_identity]
  · rintro ⟨N,hN⟩
    exact ⟨act V U N,by rw [← act_comp,hN.1,act_identity],
      by rw [← act_comp,hN.2,act_identity]⟩

theorem inverse_act (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (M : Matrix A B ℂ) : inverse (act U V M) = (inverse M).map (act V U) := by
  classical
  unfold inverse
  by_cases h : InvertibleMap M
  · have ht := (invertible_act_iff U V M).mpr h
    rw [dif_pos h,dif_pos ht,Option.map_some]
    congr 1
    apply inverse_unique (Classical.choose_spec ht)
    obtain ⟨h₁,h₂⟩ := Classical.choose_spec h
    exact ⟨by rw [← act_comp,h₁,act_identity],by rw [← act_comp,h₂,act_identity]⟩
  · rw [dif_neg h,dif_neg (fun ht => h ((invertible_act_iff U V M).mp ht)),Option.map_none]

variable {D E : Type*} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def tensorFrame (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup D ℂ) :
    Matrix.unitaryGroup (A × D) ℂ := by
  refine ⟨(U : Matrix A A ℂ) ⊗ₖ (V : Matrix D D ℂ),Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix D D ℂ)) *
    ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix D D ℂ)).conjTranspose = 1
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    mul_adjoint,mul_adjoint,Matrix.one_kronecker_one]

theorem act_tensor (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (W : Matrix.unitaryGroup D ℂ) (X : Matrix.unitaryGroup E ℂ)
    (M : Matrix A B ℂ) (N : Matrix D E ℂ) :
    act (tensorFrame U W) (tensorFrame V X) (M ⊗ₖ N) = act U V M ⊗ₖ act W X N := by
  change ((U : Matrix A A ℂ) ⊗ₖ (W : Matrix D D ℂ)) * (M ⊗ₖ N) *
    ((V : Matrix B B ℂ) ⊗ₖ (X : Matrix E E ℂ)).conjTranspose = _
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  rfl

end
end PrimitiveStanding.MatrixTransport
