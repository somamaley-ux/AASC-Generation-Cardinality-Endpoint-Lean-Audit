import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar estimate used in the shared coherent-boundary construction,
22877229 p.15. Integrating the unitary first-derivative bound retains the
source's exact one-half Taylor remainder, rather than shrinking its domain. -/
namespace PrimitiveStanding.UnitaryRemainder
open Complex ComplexConjugate MeasureTheory
open scoped Interval

noncomputable def remainder (x : ℝ) : ℂ := Complex.exp (Complex.I * x) - 1 - Complex.I * x
noncomputable def velocity (x : ℝ) : ℂ := Complex.I * (Complex.exp (Complex.I * x) - 1)

theorem hasDerivAt_remainder (x : ℝ) : HasDerivAt remainder (velocity x) x := by
  have hid : HasDerivAt (fun y : ℂ => Complex.I * y) Complex.I (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul Complex.I
  have hd := ((hid.cexp.sub_const 1).sub hid).comp_ofReal
  convert hd using 1; dsimp [remainder,velocity]; ring

theorem velocity_norm (x : ℝ) : ‖velocity x‖ ≤ |x| := by
  simpa only [velocity,norm_mul,Complex.norm_I,one_mul,Real.norm_eq_abs]
    using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)

theorem norm_remainder_nonneg (x : ℝ) (hx : 0 ≤ x) : ‖remainder x‖ ≤ x^2/2 := by
  have hv : Continuous velocity := by unfold velocity; fun_prop
  have hint : IntervalIntegrable velocity volume 0 x := hv.intervalIntegrable _ _
  have heq : (∫ s in (0:ℝ)..x, velocity s) = remainder x := by
    simpa [remainder] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_remainder s) hint
  rw [←heq]
  calc
    ‖∫ s in (0:ℝ)..x, velocity s‖ ≤ ∫ s in (0:ℝ)..x, ‖velocity s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hx
    _ ≤ ∫ s in (0:ℝ)..x, s := by
      apply intervalIntegral.integral_mono_on hx (hv.norm.intervalIntegrable 0 x) (continuous_id.intervalIntegrable 0 x)
      intro s hs
      simpa only [abs_of_nonneg hs.1] using velocity_norm s
    _ = x^2/2 := by rw [integral_id]; simp

theorem remainder_neg (x : ℝ) : remainder (-x) = conj (remainder x) := by
  simp [remainder,←Complex.exp_conj]

theorem norm_remainder (x : ℝ) : ‖remainder x‖ ≤ x^2/2 := by
  by_cases hx : 0 ≤ x
  · exact norm_remainder_nonneg x hx
  · have hn := norm_remainder_nonneg (-x) (by linarith)
    simpa only [remainder_neg,Complex.norm_conj,neg_sq] using hn

end PrimitiveStanding.UnitaryRemainder
