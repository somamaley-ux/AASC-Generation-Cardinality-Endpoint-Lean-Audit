import PrimitiveStanding.CoherentBoundary
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! A proved spectral kernel for the exact Prop.4.4 packet. The unitary
frame and real eigenvalues are actual data, not supplied remainder fields.
The scalar integral estimate is UnitaryRemainder.norm_remainder. -/
namespace PrimitiveStanding.SpectralKernel
open Matrix ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def response (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) : Matrix I I ℂ :=
  (Q : Matrix I I ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
    (Q : Matrix I I ℂ).conjTranspose

def evolution (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (t : ℝ) : Matrix.unitaryGroup I ℂ :=
  Q * CoherentBoundary.phaseDiagonal (fun i => Circle.exp (-t*d i)) * star Q

theorem spectrum_response (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) :
    spectrum ℂ (response Q d) = Set.range (fun i => (d i : ℂ)) := by
  have h := spectrum.units_conjugate (R := ℂ) (u := Unitary.toUnits Q)
    (a := Matrix.diagonal (fun i => (d i : ℂ)))
  change spectrum ℂ (response Q d) = spectrum ℂ (Matrix.diagonal (fun i => (d i : ℂ))) at h
  exact h.trans (spectrum_diagonal _)

theorem evolution_add (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (s t : ℝ) :
    evolution Q d (s+t) = evolution Q d s * evolution Q d t := by
  have hd : CoherentBoundary.phaseDiagonal (fun i => Circle.exp (-(s+t)*d i)) =
      CoherentBoundary.phaseDiagonal (fun i => Circle.exp (-s*d i)) *
        CoherentBoundary.phaseDiagonal (fun i => Circle.exp (-t*d i)) := by
    apply Subtype.ext
    change Matrix.diagonal (fun i => (Circle.exp (-(s+t)*d i) : ℂ)) =
      Matrix.diagonal (fun i => (Circle.exp (-s*d i) : ℂ)) *
        Matrix.diagonal (fun i => (Circle.exp (-t*d i) : ℂ))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [neg_add,add_mul,Circle.exp_add,Circle.coe_mul]
  simp only [evolution,hd,Unitary.star_eq_inv]
  group

theorem evolution_zero (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) : evolution Q d 0 = 1 := by
  have h : CoherentBoundary.phaseDiagonal (fun i => Circle.exp (-0*d i)) =
      (1 : Matrix.unitaryGroup I ℂ) := by
    apply Subtype.ext
    change Matrix.diagonal (fun i => (Circle.exp (-0*d i) : ℂ)) = 1
    simp
  simp only [evolution,h,mul_one,Unitary.star_eq_inv,mul_inv_cancel]

theorem evolution_entry (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (t : ℝ) (i j : I) :
    (evolution Q d t : Matrix I I ℂ) i j =
      ∑ k, Q i k * Complex.exp (Complex.I * (-t*d k)) * conj (Q j k) := by
  change ((Q : Matrix I I ℂ) * Matrix.diagonal (fun k => (Circle.exp (-t*d k) : ℂ)) *
    (Q : Matrix I I ℂ).conjTranspose) i j = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Circle.coe_exp,Complex.star_def,
    Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  funext k
  congr 2
  congr 1
  ring

theorem response_entry (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (i j : I) :
    response Q d i j = ∑ k, Q i k * (d k : ℂ) * conj (Q j k) := by
  unfold response
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.star_def]

theorem identity_entry (Q : Matrix.unitaryGroup I ℂ) (i j : I) :
    (1 : Matrix I I ℂ) i j = ∑ k, Q i k * conj (Q j k) := by
  rw [←Unitary.coe_mul_star_self Q]
  rfl

theorem remainder_entry (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (t : ℝ) (i j : I) :
    (evolution Q d t : Matrix I I ℂ) i j - (1 : Matrix I I ℂ) i j +
      Complex.I*t*response Q d i j =
      ∑ k, Q i k * UnitaryRemainder.remainder (-t*d k) * conj (Q j k) := by
  rw [evolution_entry,identity_entry,response_entry,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [UnitaryRemainder.remainder,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem remainder_bound (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (K : ℝ)
    (_hK : 0 ≤ K) (hd : ∀ k, |d k| ≤ K) (t : ℝ) (i j : I) :
    ‖(evolution Q d t : Matrix I I ℂ) i j - (1 : Matrix I I ℂ) i j +
      Complex.I*t*response Q d i j‖ ≤ K^2*t^2/2 := by
  rw [remainder_entry]
  let C := K^2*t^2/2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs (k : I) : ‖UnitaryRemainder.remainder (-t*d k)‖ ≤ C := by
    have hn := UnitaryRemainder.norm_remainder (-t*d k)
    have hab := abs_le.mp (hd k)
    have hh : (d k)^2 ≤ K^2 := by nlinarith
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hh)]
  calc
    _ ≤ ∑ k, ‖Q i k * UnitaryRemainder.remainder (-t*d k) * conj (Q j k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, C * (‖Q i k‖*‖Q j k‖) := by
      apply Finset.sum_le_sum
      intro k _
      simp only [norm_mul,Complex.norm_conj]
      nlinarith [mul_nonneg (norm_nonneg (Q i k)) (sub_nonneg.mpr (hs k)),
        mul_nonneg (norm_nonneg (Q j k))
          (mul_nonneg (norm_nonneg (Q i k)) (sub_nonneg.mpr (hs k)))]
    _ = C * ∑ k, ‖Q i k‖*‖Q j k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ C*1 := mul_le_mul_of_nonneg_left (CoherentBoundary.row_product_sum Q i j) hC
    _ = _ := mul_one C

theorem evolution_eq_exp (Q : Matrix.unitaryGroup I ℂ) (d : I → ℝ) (t : ℝ) :
    (evolution Q d t : Matrix I I ℂ) = NormedSpace.exp ((-Complex.I*t) • response Q d) := by
  let D : Matrix I I ℂ := Matrix.diagonal (fun k => (d k : ℂ))
  have hc := Matrix.exp_units_conj (Unitary.toUnits Q) ((-Complex.I*t) • D)
  change NormedSpace.exp ((Q : Matrix I I ℂ) * ((-Complex.I*t) • D) *
    (Q : Matrix I I ℂ).conjTranspose) =
    (Q : Matrix I I ℂ) * NormedSpace.exp ((-Complex.I*t) • D) *
    (Q : Matrix I I ℂ).conjTranspose at hc
  have ha : (Q : Matrix I I ℂ) * ((-Complex.I*t) • D) *
      (Q : Matrix I I ℂ).conjTranspose = (-Complex.I*t) • response Q d := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [ha] at hc
  rw [hc]
  change (Q : Matrix I I ℂ) * Matrix.diagonal (fun k => (Circle.exp (-t*d k) : ℂ)) *
    (Q : Matrix I I ℂ).conjTranspose = _
  congr 2
  dsimp only [D]
  rw [←Matrix.diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext k
  simp only [Circle.coe_exp,Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [Complex.exp_eq_exp_ℂ]
  congr 1
  ring

end
end PrimitiveStanding.SpectralKernel
