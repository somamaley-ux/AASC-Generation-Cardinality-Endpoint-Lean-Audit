import PrimitiveStanding.NeutralResponse
import PrimitiveStanding.UnitaryRemainder
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Shared coherent kernel of 22877229 p.15. One spectral realization
constructs the entire unitary family; endpoint channels are readers of
that one family. Exact source and uniform-receiver contract consulted. -/
namespace PrimitiveStanding.CoherentBoundary
open Matrix ComplexConjugate
open scoped ComplexOrder MatrixOrder
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
noncomputable section

def phaseDiagonal (z : I → Circle) : Matrix.unitaryGroup I ℂ := by
  refine ⟨Matrix.diagonal (fun i => (z i : ℂ)),Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change Matrix.diagonal (fun i => (z i : ℂ)) *
    (Matrix.diagonal (fun i => (z i : ℂ))).conjTranspose = 1
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  simp only [Pi.star_apply]
  have h : (fun i => (z i : ℂ) * star (z i : ℂ)) = (fun _ => (1 : ℂ)) := by
    funext i
    rw [Complex.star_def,←Circle.coe_inv_eq_conj,←Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  rw [h]
  simp

def hermitian : (NeutralResponse.response (I := I)).IsHermitian := NeutralResponse.response_posDef.1
def eigenvalues : I → ℝ := (hermitian (I := I)).eigenvalues
def eigenframe : Matrix.unitaryGroup I ℂ := (hermitian (I := I)).eigenvectorUnitary
def diagonalEvolution (t : ℝ) : Matrix.unitaryGroup I ℂ :=
  phaseDiagonal (fun i => Circle.exp (-t * eigenvalues i))
def evolution (t : ℝ) : Matrix.unitaryGroup I ℂ :=
  eigenframe * diagonalEvolution t * star eigenframe

theorem diagonalEvolution_zero : diagonalEvolution (I := I) 0 = 1 := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => (Circle.exp (-0 * eigenvalues i) : ℂ)) = 1
  simp

theorem diagonalEvolution_add (s t : ℝ) :
    diagonalEvolution (I := I) (s+t) = diagonalEvolution s * diagonalEvolution t := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => (Circle.exp (-(s+t) * eigenvalues i) : ℂ)) =
    Matrix.diagonal (fun i => (Circle.exp (-s * eigenvalues i) : ℂ)) *
      Matrix.diagonal (fun i => (Circle.exp (-t * eigenvalues i) : ℂ))
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [neg_add,add_mul,Circle.exp_add,Circle.coe_mul]

theorem evolution_zero : evolution (I := I) 0 = 1 := by
  simp only [evolution,diagonalEvolution_zero,mul_one,Unitary.star_eq_inv,mul_inv_cancel]

theorem evolution_add (s t : ℝ) : evolution (I := I) (s+t) = evolution s * evolution t := by
  simp only [evolution,diagonalEvolution_add,Unitary.star_eq_inv]
  group

theorem evolution_unitary (t : ℝ) :
    (evolution (I := I) t : Matrix I I ℂ) * (evolution (I := I) t : Matrix I I ℂ).conjTranspose = 1 :=
  Unitary.coe_mul_star_self _

theorem spectral_response : NeutralResponse.response (I := I) =
    (eigenframe (I := I) : Matrix I I ℂ) * Matrix.diagonal (fun i => (eigenvalues i : ℂ)) *
      (eigenframe (I := I) : Matrix I I ℂ).conjTranspose := by
  exact (hermitian (I := I)).spectral_theorem

theorem row_square_sum (U : Matrix.unitaryGroup I ℂ) (i : I) : ∑ k, ‖U i k‖^2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (Unitary.coe_mul_star_self U) i) i)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ←Complex.ofReal_pow] using h

theorem row_product_sum (U : Matrix.unitaryGroup I ℂ) (i j : I) :
    ∑ k, ‖U i k‖ * ‖U j k‖ ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖U i k‖) (fun k => ‖U j k‖)
  rw [row_square_sum,row_square_sum] at h
  nlinarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => mul_nonneg (norm_nonneg (U i k)) (norm_nonneg (U j k)))]

theorem evolution_entry (t : ℝ) (i j : I) :
    (evolution (I := I) t : Matrix I I ℂ) i j =
      ∑ k, eigenframe i k * Complex.exp (Complex.I * (-t * eigenvalues k)) *
        conj (eigenframe j k) := by
  change ((eigenframe (I := I) : Matrix I I ℂ) *
    Matrix.diagonal (fun k => (Circle.exp (-t * eigenvalues k) : ℂ)) *
      (eigenframe (I := I) : Matrix I I ℂ).conjTranspose : Matrix I I ℂ) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Circle.coe_exp,Complex.star_def,
    Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  funext k
  congr 2
  congr 1
  ring

theorem spectral_entry (i j : I) : NeutralResponse.response (I := I) i j =
    ∑ k, eigenframe i k * (eigenvalues k : ℂ) * conj (eigenframe j k) := by
  rw [spectral_response]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]

theorem identity_entry (i j : I) : (1 : Matrix I I ℂ) i j =
    ∑ k, eigenframe i k * conj (eigenframe j k) := by
  rw [← Unitary.coe_mul_star_self (eigenframe (I := I))]
  rfl

theorem remainder_entry (t : ℝ) (i j : I) :
    (evolution (I := I) t : Matrix I I ℂ) i j - (1 : Matrix I I ℂ) i j +
      Complex.I * t * NeutralResponse.response (I := I) i j =
    ∑ k, eigenframe i k * UnitaryRemainder.remainder (-t * eigenvalues k) *
      conj (eigenframe j k) := by
  rw [evolution_entry,identity_entry,spectral_entry,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [UnitaryRemainder.remainder,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem eigenvalue_nonneg (k : I) : 0 ≤ eigenvalues k := by
  exact le_of_lt (((hermitian (I := I)).posDef_iff_eigenvalues_pos.mp
    (NeutralResponse.response_posDef (I := I))) k)

theorem scalar_remainder_bound (t : ℝ) (k : I) :
    ‖UnitaryRemainder.remainder (-t * eigenvalues k)‖ ≤
      2 * (Fintype.card I : ℝ)^2 * t^2 := by
  have h := UnitaryRemainder.norm_remainder (-t * eigenvalues k)
  have hu := NeutralResponse.eigenvalue_upper k
  change eigenvalues k ≤ 2 * Fintype.card I at hu
  have hl := eigenvalue_nonneg k
  have hs : (eigenvalues k)^2 ≤ 4 * (Fintype.card I : ℝ)^2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]

/-- The exact source remainder bound, entry by entry, on the one shared
kernel. This is sufficient for every source/detection transfer reader. -/
theorem entry_remainder_bound (t : ℝ) (i j : I) :
    ‖(evolution (I := I) t : Matrix I I ℂ) i j - (1 : Matrix I I ℂ) i j +
      Complex.I * t * NeutralResponse.response (I := I) i j‖ ≤
      2 * (Fintype.card I : ℝ)^2 * t^2 := by
  rw [remainder_entry]
  let K : ℝ := 2 * (Fintype.card I : ℝ)^2 * t^2
  have hK : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ ∑ k, ‖eigenframe i k * UnitaryRemainder.remainder (-t * eigenvalues k) *
        conj (eigenframe j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, K * (‖eigenframe i k‖ * ‖eigenframe j k‖) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_mul,Complex.norm_conj]
      have h := scalar_remainder_bound t k
      change _ ≤ K at h
      nlinarith [mul_nonneg (norm_nonneg (eigenframe i k)) (sub_nonneg.mpr h),
        mul_nonneg (norm_nonneg (eigenframe j k))
          (mul_nonneg (norm_nonneg (eigenframe i k)) (sub_nonneg.mpr h))]
    _ = K * ∑ k, ‖eigenframe i k‖ * ‖eigenframe j k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left (row_product_sum eigenframe i j) hK
    _ = _ := mul_one K

theorem offdiagonal_lower (t : ℝ) (ht : 0 ≤ t) {i j : I} (hij : i ≠ j) :
    t - 2 * (Fintype.card I : ℝ)^2 * t^2 ≤
      ‖(evolution (I := I) t : Matrix I I ℂ) j i‖ := by
  have h := entry_remainder_bound t j i
  rw [Matrix.one_apply_ne hij.symm,sub_zero,NeutralResponse.offdiagonal_one hij.symm,mul_one] at h
  have htri := norm_sub_le ((evolution (I := I) t : Matrix I I ℂ) j i + Complex.I * t)
    ((evolution (I := I) t : Matrix I I ℂ) j i)
  simp only [add_sub_cancel_left,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,one_mul] at htri
  linarith

/-- The spectral construction is the matrix exponential in the declared
coherent vacuum model, not a collection of independent channel fits. -/
theorem evolution_eq_exp (t : ℝ) :
    (evolution (I := I) t : Matrix I I ℂ) =
      NormedSpace.exp ((-Complex.I * t) • NeutralResponse.response (I := I)) := by
  let Q := eigenframe (I := I)
  let D : Matrix I I ℂ := Matrix.diagonal (fun k => (eigenvalues k : ℂ))
  have hconj := Matrix.exp_units_conj (Unitary.toUnits Q) ((-Complex.I * t) • D)
  change NormedSpace.exp ((Q : Matrix I I ℂ) * ((-Complex.I * t) • D) *
    (Q : Matrix I I ℂ).conjTranspose) =
    (Q : Matrix I I ℂ) * NormedSpace.exp ((-Complex.I * t) • D) *
      (Q : Matrix I I ℂ).conjTranspose at hconj
  have harg : (Q : Matrix I I ℂ) * ((-Complex.I * t) • D) *
      (Q : Matrix I I ℂ).conjTranspose =
        (-Complex.I * t) • NeutralResponse.response (I := I) := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [spectral_response]
  rw [harg] at hconj
  rw [hconj]
  change (Q : Matrix I I ℂ) * Matrix.diagonal (fun k => (Circle.exp (-t * eigenvalues k) : ℂ)) *
      (Q : Matrix I I ℂ).conjTranspose = _
  congr 2
  dsimp only [D]
  rw [← Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext k
  simp only [Circle.coe_exp,Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [Complex.exp_eq_exp_ℂ]
  congr 1
  ring

theorem simultaneous_transfer (t : ℝ) (ht : 0 < t)
    (hsmall : t ≤ 1 / (4 * (Fintype.card I : ℝ)^2)) {i j : I} (hij : i ≠ j) :
    t/2 ≤ ‖(evolution (I := I) t : Matrix I I ℂ) j i‖ ∧
      (evolution (I := I) t : Matrix I I ℂ) j i ≠ 0 := by
  have hn : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hmul : t * (4 * (Fintype.card I : ℝ)^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hsmall
  have hb := offdiagonal_lower t ht.le hij
  have htbound : t/2 ≤ ‖(evolution (I := I) t : Matrix I I ℂ) j i‖ := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hmul)]
  refine ⟨htbound,?_⟩
  intro hz
  rw [hz,norm_zero] at htbound
  linarith

def boundaryProjection (i : I) : Matrix I I ℂ := UniformResponse.occurrence i

def readout (t : ℝ) (i j : I) : ℂ := Matrix.trace
  (boundaryProjection j * (evolution (I := I) t : Matrix I I ℂ) * boundaryProjection i *
    (evolution (I := I) t : Matrix I I ℂ).conjTranspose)

theorem readout_eq (t : ℝ) (i j : I) :
    readout t i j = (‖(evolution (I := I) t : Matrix I I ℂ) j i‖^2 : ℝ) := by
  unfold readout boundaryProjection
  simp only [UniformResponse.occurrence,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
  simp [Matrix.mul_apply,Matrix.single,ite_and,Matrix.conjTranspose_apply,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem readout_positive (t : ℝ) (ht : 0 < t)
    (hsmall : t ≤ 1 / (4 * (Fintype.card I : ℝ)^2)) {i j : I} (hij : i ≠ j) :
    0 < (readout t i j).re := by
  rw [readout_eq,Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr (simultaneous_transfer t ht hsmall hij).2)

/-- The same common parameters determine the propagation time on every
channel. Only the declared positive-energy domain is admitted. -/
def propagationTime (μ L E : ℝ) : ℝ := μ^2 * L / (2 * E)

theorem propagationTime_positive (μ L E : ℝ) (hμ : 0 < μ) (hL : 0 < L) (hE : 0 < E) :
    0 < propagationTime μ L E := by unfold propagationTime; positivity

/-- Boundary labels are not conserved interior labels: every distinct
channel is coupled by the one neutral response. -/
theorem response_not_commute {i j : I} (hij : i ≠ j) :
    ¬ Commute (boundaryProjection i) (NeutralResponse.response (I := I)) := by
  intro hc
  have h := congrFun (congrFun hc.eq i) j
  simp [boundaryProjection,UniformResponse.occurrence,Matrix.mul_apply,Matrix.single,
    ite_and,hij,NeutralResponse.offdiagonal_one hij] at h

end
end PrimitiveStanding.CoherentBoundary
