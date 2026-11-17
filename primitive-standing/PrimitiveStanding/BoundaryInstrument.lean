import PrimitiveStanding.CoherentBoundary
import PrimitiveStanding.IntrinsicProjectors

/-! Source/preparation/effect normalization for the one declared coherent
boundary model, Def.2.1 / Section 4; the law-only receiving scope and
PCR-5 Section 18's channel/failure clauses were consulted. -/
namespace PrimitiveStanding.BoundaryInstrument
open Matrix ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem column_square_sum (U : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ k, ‖U k i‖^2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (Unitary.coe_star_mul_self U) i) i)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,mul_comm] using h

theorem probability_nonnegative (t : ℝ) (i j : I) :
    0 ≤ (CoherentBoundary.readout t i j).re := by
  rw [CoherentBoundary.readout_eq,Complex.ofReal_re]
  exact sq_nonneg _

theorem probability_real (t : ℝ) (i j : I) :
    (CoherentBoundary.readout t i j).im = 0 := by
  rw [CoherentBoundary.readout_eq]
  exact Complex.ofReal_im _

theorem probability_normalized (t : ℝ) (i : I) :
    ∑ j, CoherentBoundary.readout t i j = 1 := by
  simp only [CoherentBoundary.readout_eq]
  rw [← Complex.ofReal_sum,column_square_sum,Complex.ofReal_one]

def nullEffect : Matrix I I ℂ := 0

theorem effects_complete : (∑ i : I, UniformResponse.occurrence i) + nullEffect = 1 := by
  rw [nullEffect,add_zero,IntrinsicProjectors.occurrence_resolution]

theorem null_readout (t : ℝ) (i : I) : Matrix.trace
    (nullEffect * (CoherentBoundary.evolution (I := I) t : Matrix I I ℂ) *
      UniformResponse.occurrence i * (CoherentBoundary.evolution (I := I) t : Matrix I I ℂ).conjTranspose) = 0 := by
  simp [nullEffect]

/-- A successful physical null outcome is zero; it is distinct from an
undefined protocol whose partial interpretation is none. -/
theorem null_is_successful : (some (0 : ℂ) : Option ℂ) ≠ none := by simp

/-- EFT/mass and propagation views use the same response and clock. -/
theorem propagation_from_mass (μ L E : ℝ) (hE : 0 < E) :
    (CoherentBoundary.evolution (I := I) (CoherentBoundary.propagationTime μ L E) : Matrix I I ℂ) =
      NormedSpace.exp ((-Complex.I * ((L/(2*E) : ℝ) : ℂ)) •
        ((NeutralResponse.mass (I := I) μ).conjTranspose * NeutralResponse.mass μ)) := by
  rw [CoherentBoundary.evolution_eq_exp,NeutralResponse.mass_response,smul_smul]
  congr 1
  congr 1
  unfold CoherentBoundary.propagationTime
  push_cast
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hE
  field_simp

end
end PrimitiveStanding.BoundaryInstrument
