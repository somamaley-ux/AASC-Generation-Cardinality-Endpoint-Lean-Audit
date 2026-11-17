import PrimitiveStanding.CompleteRank
import PrimitiveStanding.DecoratedAction
import PrimitiveStanding.OperatorRemainder

namespace PrimitiveStanding.AuxiliaryTests
noncomputable section
open scoped Matrix.Norms.L2Operator

theorem one_rank : Module.finrank ℝ (RealRank.Space (Fin 1)) = 0 := by
  simpa using CompleteRank.finrank 1 (by decide)
theorem two_rank : Module.finrank ℝ (RealRank.Space (Fin 2)) = 0 := by
  simpa using CompleteRank.finrank 2 (by decide)
theorem three_rank : Module.finrank ℝ (RealRank.Space (Fin 3)) = 1 := by
  simpa using CompleteRank.finrank 3 (by decide)
theorem four_rank : Module.finrank ℝ (RealRank.Space (Fin 4)) = 3 := by
  simpa using CompleteRank.finrank 4 (by decide)
theorem five_rank : Module.finrank ℝ (RealRank.Space (Fin 5)) = 6 := by
  simpa using CompleteRank.finrank 5 (by decide)
theorem four_not_rank_one : Module.finrank ℝ (RealRank.Space (Fin 4)) ≠ 1 := by
  rw [four_rank]; norm_num

theorem integral_four_rank : Module.finrank ℤ (PhaseQuotient (Fin 4) ℤ) = 3 := by
  simpa using CompleteRank.integral_free_rank 3

theorem actual_coordinate_roundtrip (q : PhaseQuotient (Fin 5) ℤ) :
    (CompleteRank.coordinates ℤ 4).symm (CompleteRank.coordinates ℤ 4 q) = q :=
  (CompleteRank.coordinates ℤ 4).symm_apply_apply q

theorem coordinates_rephasing (c : Cochain (Fin 5) ℤ) (φ : Fin 5 → ℤ) :
    CompleteRank.coordinates ℤ 4 (phaseClass (c + gradient φ)) =
      CompleteRank.coordinates ℤ 4 (phaseClass c) := by
  rw [rephasing_class]

theorem rotation_orientation :
    DecoratedAction.orientation (Equiv.refl (Fin 3)) (finRotate 3) =
      DecoratedAction.orientation (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)) :=
  DecoratedAction.cyclic_matching _ _

theorem reflection_not_in_even_orbit :
    ¬∃ σ : alternatingGroup (Fin 3), ∀ r,
      (σ : Equiv.Perm (Fin 3)) r = Equiv.swap (0 : Fin 3) 1 r := by
  intro h
  have he := (DecoratedAction.matching_orientation_orbit (Equiv.refl (Fin 3))
    (Equiv.refl (Fin 3)) (Equiv.swap (0 : Fin 3) 1)).mpr h
  exact (DecoratedAction.reflection_mismatching (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3))) he.symm

theorem distinct_labels_rigid (σ : DecoratedAction.preserving (fun r : Fin 3 => r)) :
    (σ : Equiv.Perm (Fin 3)) = 1 :=
  DecoratedAction.rigid_decoration _ Function.injective_id σ

theorem uniform_operator_estimate (t : ℝ) :
    ‖(CoherentBoundary.evolution (I := Fin 4) t : Matrix (Fin 4) (Fin 4) ℂ) - 1 +
      (Complex.I*t) • NeutralResponse.response‖ ≤ 32*t^2 := by
  have h := OperatorRemainder.uniform_remainder_bound (I := Fin 4) t
  norm_num at h
  exact h

theorem numerical_operator_estimate (t : ℝ) :
    ‖(NumericalBoundary.evolution t : Matrix (Fin 3) (Fin 3) ℂ) - 1 +
      (Complex.I*t) • NumericalBoundary.N‖ ≤ 8*t^2 :=
  OperatorRemainder.numerical_remainder_bound t

theorem wrong_spectral_bound_rejected : ¬ |NumericalBoundary.eigenvalues 2| ≤ 3 := by
  change ¬ |(4 : ℝ)| ≤ 3
  norm_num
end
end PrimitiveStanding.AuxiliaryTests
