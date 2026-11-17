import PrimitiveStanding.UniformResponse
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Spectral simplicity for the actual uniform response. The source's
separated Gershgorin disks imply one-dimensional eigenspaces. The strengthened
pointwise disk lemma below adapts mathlib's `eigenvalue_mem_ball` proof
(Mathlib/LinearAlgebra/Matrix/Gershgorin.lean, Apache-2.0) to retain the
nonzero coordinate of the particular input eigenvector. -/
namespace PrimitiveStanding.SeparatedSpectrum
open Matrix
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

theorem eigenvector_disk (A : Matrix I I ℂ) (μ : ℂ) (v : I → ℂ)
    (he : A *ᵥ v = μ • v) (hne : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖)
  have hvi : v i ≠ 0 := by
    contrapose! hne
    ext j
    rw [Pi.zero_apply,←norm_le_zero_iff]
    have hj := hi ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
    simpa [hne] using hj
  have hle : ∀ j, ‖v j * (v i)⁻¹‖ ≤ 1 := by
    intro j
    rw [norm_mul,norm_inv,mul_inv_le_iff₀ (norm_pos_iff.mpr hvi),one_mul]
    exact hi ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
  refine ⟨i,hvi,?_⟩
  rw [norm_sub_rev]
  calc
    ‖A i i - μ‖ = ‖(A i i * v i - μ * v i) * (v i)⁻¹‖ := by congr 1; field
    _ = ‖(A i i * v i - ∑ j, A i j * v j) * (v i)⁻¹‖ := by
      have hh : μ * v i = ∑ j, A i j * v j := (congrFun he i).symm
      rw [hh]
    _ = ‖(∑ j ∈ Finset.univ.erase i, A i j * v j) * (v i)⁻¹‖ := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),←neg_sub,neg_mul,norm_neg]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j * (v i)⁻¹‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (le_of_eq (by simp_rw [mul_assoc,norm_mul]))
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (norm_nonneg _) (hle j)

def SimpleSpectrum (A : Matrix I I ℂ) : Prop :=
  ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) μ) ≤ 1

theorem simple_of_disjoint_disks (A : Matrix I I ℂ) (d : I → ℝ) (r : ℝ)
    (diag : ∀ i, A i i = d i)
    (radius : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤ r)
    (separated : ∀ i j, i ≠ j →
      2 * r < |d i - d j|) : SimpleSpectrum A := by
  intro μ
  let E := Module.End.eigenspace (Matrix.toLin' A) μ
  change Module.finrank ℂ E ≤ 1
  by_cases hE : E = ⊥
  · rw [hE]; simp
  have hvExists : ∃ v ∈ E, v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hE
    exact (Submodule.eq_bot_iff E).mpr h
  obtain ⟨v,hv,hvn⟩ := hvExists
  have hv' : A *ᵥ v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv
  obtain ⟨k,_,hk⟩ := eigenvector_disk _ μ v hv' hvn
  rw [diag k] at hk
  have hkBound := hk.trans (radius k)
  let evaluation : E →ₗ[ℂ] ℂ := (LinearMap.proj k).comp E.subtype
  have injective : Function.Injective evaluation := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hn
    have hw : A *ᵥ (x.val - y.val) = μ • (x.val - y.val) := by
      exact Module.End.mem_eigenspace_iff.mp (E.sub_mem x.property y.property)
    obtain ⟨j,hj,hjDisk⟩ := eigenvector_disk _ μ (x.val - y.val) hw hn
    have hjk : j ≠ k := by
      intro h
      subst j
      apply hj
      change x.val k - y.val k = 0
      exact sub_eq_zero.mpr hxy
    rw [diag j] at hjDisk
    have hjBound := hjDisk.trans (radius j)
    have dist : |d j - d k| ≤ 2 * r := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (d j : ℂ) μ (d k : ℂ)
      rw [norm_sub_rev (d j : ℂ) μ] at ht
      have hreal : ‖(d j : ℂ) - (d k : ℂ)‖ = |d j - d k| := by
        rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [hreal] at ht
      linarith
    exact (not_le_of_gt (separated j k hjk)) dist
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective injective

theorem response_simple (c : Cochain I Phase) (d : I → ℝ)
    (separated : ∀ i j, i ≠ j →
      2 * ((Fintype.card I - 1 : ℕ) : ℝ) < |d i - d j|) :
    SimpleSpectrum (UniformResponse.response c d) :=
  simple_of_disjoint_disks _ d _ (UniformResponse.response_diagonal c d)
    (fun i => le_of_eq (UniformResponse.radius_eq c d i)) separated

theorem diagonal_simple (d : I → ℝ) (hd : Function.Injective d) :
    SimpleSpectrum (Matrix.diagonal (fun i => (d i : ℂ))) := by
  apply simple_of_disjoint_disks _ d 0
  · intro i; simp
  · intro i
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    simp [Ne.symm (Finset.ne_of_mem_erase hj)]
  · intro i j hij
    simpa only [mul_zero] using abs_pos.mpr (sub_ne_zero.mpr (fun h => hij (hd h)))

omit [DecidableEq I] in
theorem chosenDiagonal_separated (i j : I) (hij : i ≠ j) :
    2 * ((Fintype.card I - 1 : ℕ) : ℝ) <
      |UniformResponse.chosenDiagonal i - UniformResponse.chosenDiagonal j| := by
  have hN : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty I)
  have hr : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  have hv : (Fintype.equivFin I i).val ≠ (Fintype.equivFin I j).val := by
    intro h
    exact hij ((Fintype.equivFin I).injective (Fin.ext h))
  rcases lt_or_gt_of_ne hv with h | h
  · have hg : ((Fintype.equivFin I i).val : ℝ) + 1 ≤ (Fintype.equivFin I j).val := by
      exact_mod_cast Nat.succ_le_of_lt h
    have hm := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 3 * Fintype.card I)
    have ha := neg_le_abs (UniformResponse.chosenDiagonal i - UniformResponse.chosenDiagonal j)
    dsimp [UniformResponse.chosenDiagonal] at ha ⊢
    nlinarith
  · have hg : ((Fintype.equivFin I j).val : ℝ) + 1 ≤ (Fintype.equivFin I i).val := by
      exact_mod_cast Nat.succ_le_of_lt h
    have hm := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 3 * Fintype.card I)
    have ha := le_abs_self (UniformResponse.chosenDiagonal i - UniformResponse.chosenDiagonal j)
    dsimp [UniformResponse.chosenDiagonal] at ha ⊢
    nlinarith

theorem chosen_response_simple (c : Cochain I Phase) :
    SimpleSpectrum (UniformResponse.response c UniformResponse.chosenDiagonal) :=
  response_simple c _ chosenDiagonal_separated

end PrimitiveStanding.SeparatedSpectrum
