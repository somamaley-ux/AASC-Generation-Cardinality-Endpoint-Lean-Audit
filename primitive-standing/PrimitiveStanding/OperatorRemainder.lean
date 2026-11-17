import PrimitiveStanding.NumericalBoundary
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! DOI 22877229, §4 pp.15–17. The norm here is explicitly the L²
operator norm. Companion operator-norm-source-contract.json consulted.
Unitary diagonalization converts the proved scalar integral remainder
into the operator estimate, separately from the entrywise estimates. -/
namespace PrimitiveStanding.OperatorRemainder
open Matrix ComplexConjugate
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 800000
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem conjugate_norm (Q : Matrix.unitaryGroup I ℂ) (d : I → ℂ) :
    ‖(Q : Matrix I I ℂ) * Matrix.diagonal d * (Q : Matrix I I ℂ).conjTranspose‖ = ‖d‖ := by
  change ‖(Q : Matrix I I ℂ) * Matrix.diagonal d * star (Q : Matrix I I ℂ)‖ = _
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem Q.property),
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

theorem response_bound (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hd : ∀ k, |d k| ≤ K) :
    ‖SpectralKernel.response Q d‖ ≤ K := by
  rw [SpectralKernel.response, conjugate_norm]
  exact (pi_norm_le_iff_of_nonneg hK).mpr (fun k => by simpa using hd k)

theorem remainder_matrix (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (t : ℝ) :
    (SpectralKernel.evolution Q d t : Matrix I I ℂ) - 1 +
        (Complex.I*t) • SpectralKernel.response Q d =
      (Q : Matrix I I ℂ) * Matrix.diagonal (fun k => UnitaryRemainder.remainder (-t*d k)) *
        (Q : Matrix I I ℂ).conjTranspose := by
  ext i j
  rw [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    SpectralKernel.remainder_entry,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]

theorem remainder_bound (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ)
    (K : ℝ) (_hK : 0 ≤ K) (hd : ∀ k, |d k| ≤ K) (t : ℝ) :
    ‖(SpectralKernel.evolution Q d t : Matrix I I ℂ) - 1 +
      (Complex.I*t) • SpectralKernel.response Q d‖ ≤ K^2*t^2/2 := by
  rw [remainder_matrix,conjugate_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K^2*t^2/2)).mpr
  intro k
  have hs := UnitaryRemainder.norm_remainder (-t*d k)
  have hab := abs_le.mp (hd k)
  have hh : (d k)^2 ≤ K^2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hh)]

theorem uniform_response_bound : ‖NeutralResponse.response (I := I)‖ ≤ 2 * Fintype.card I := by
  rw [CoherentBoundary.spectral_response]
  apply response_bound
  · positivity
  · intro k
    rw [abs_of_nonneg (CoherentBoundary.eigenvalue_nonneg k)]
    exact NeutralResponse.eigenvalue_upper k

theorem uniform_remainder_bound (t : ℝ) :
    ‖(CoherentBoundary.evolution (I := I) t : Matrix I I ℂ) - 1 +
      (Complex.I*t) • NeutralResponse.response (I := I)‖ ≤
        2 * (Fintype.card I : ℝ)^2 * t^2 := by
  have he : (CoherentBoundary.evolution (I := I) t : Matrix I I ℂ) - 1 +
      (Complex.I*t) • NeutralResponse.response =
      (CoherentBoundary.eigenframe (I := I) : Matrix I I ℂ) *
        Matrix.diagonal (fun k => UnitaryRemainder.remainder (-t*CoherentBoundary.eigenvalues k)) *
        (CoherentBoundary.eigenframe (I := I) : Matrix I I ℂ).conjTranspose := by
    ext i j
    rw [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      CoherentBoundary.remainder_entry,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]
  rw [he,conjugate_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*(Fintype.card I : ℝ)^2*t^2)).mpr
  exact CoherentBoundary.scalar_remainder_bound t

theorem numerical_response_bound : ‖NumericalBoundary.N‖ ≤ 4 := by
  rw [←NumericalBoundary.response_eq]
  apply response_bound _ _ 4 (by norm_num)
  intro k; fin_cases k <;> norm_num [NumericalBoundary.eigenvalues]

theorem numerical_remainder_bound (t : ℝ) :
    ‖(NumericalBoundary.evolution t : Matrix (Fin 3) (Fin 3) ℂ) - 1 +
      (Complex.I*t) • NumericalBoundary.N‖ ≤ 8*t^2 := by
  have hd : ∀ k, |NumericalBoundary.eigenvalues k| ≤ 4 := by
    intro k; fin_cases k <;> norm_num [NumericalBoundary.eigenvalues]
  have h := remainder_bound NumericalBoundary.frame NumericalBoundary.eigenvalues 4 (by norm_num) hd t
  rw [NumericalBoundary.response_eq] at h
  convert h using 1; ring
end
end PrimitiveStanding.OperatorRemainder
