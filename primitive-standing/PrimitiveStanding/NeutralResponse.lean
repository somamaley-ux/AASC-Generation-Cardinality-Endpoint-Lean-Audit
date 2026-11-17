import PrimitiveStanding.SeparatedSpectrum

/-! The shared law-only neutral response in 22877229, PDF p.15:
N = diag(1,...,n) + 11ᵀ. Source pp.14–17 and the uniform-receiver
Companion contract were consulted. This module constructs its response
and spectral facts; it does not replace the propagation/domain proof. -/
namespace PrimitiveStanding.NeutralResponse
open Matrix
open scoped ComplexOrder MatrixOrder
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

noncomputable def baseDiagonal (i : I) : ℝ := (Fintype.equivFin I i).val + 1

omit [DecidableEq I] in
theorem baseDiagonal_positive (i : I) : 0 < baseDiagonal i := by
  unfold baseDiagonal; positivity

omit [DecidableEq I] in
theorem baseDiagonal_injective : Function.Injective (baseDiagonal (I := I)) := by
  intro i j h
  apply (Fintype.equivFin I).injective
  apply Fin.ext
  have h' : ((Fintype.equivFin I i).val : ℝ) = (Fintype.equivFin I j).val := by
    simpa only [baseDiagonal,add_left_inj] using h
  exact_mod_cast h'

noncomputable def response : Matrix I I ℂ :=
  Matrix.diagonal (fun i => (baseDiagonal i : ℂ)) +
    Matrix.vecMulVec (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))

theorem response_posDef : (response (I := I)).PosDef := by
  apply Matrix.PosDef.add_posSemidef
  · apply Matrix.PosDef.diagonal
    intro i
    exact_mod_cast baseDiagonal_positive i
  · have hstar : star (fun _ : I => (1 : ℂ)) = (fun _ : I => (1 : ℂ)) := by
      funext i; simp
    simpa only [hstar] using Matrix.posSemidef_vecMulVec_self_star (fun _ : I => (1 : ℂ))

theorem response_mulVec (v : I → ℂ) (i : I) :
    (response *ᵥ v) i = (baseDiagonal i : ℂ) * v i + ∑ j, v j := by
  rw [response,Matrix.add_mulVec,Pi.add_apply,Matrix.mulVec_diagonal]
  simp [Matrix.mulVec,Matrix.vecMulVec,dotProduct]

/-- A rank-one update of a simple diagonal has simple eigenspaces here:
the sum functional is injective on each eigenspace. This proves the source's
simplicity claim without assuming secular roots or storing simple spectrum. -/
theorem response_simple : SeparatedSpectrum.SimpleSpectrum (response (I := I)) := by
  intro μ
  let E := Module.End.eigenspace (Matrix.toLin' (response (I := I))) μ
  let evaluation : E →ₗ[ℂ] ℂ := (∑ i : I, LinearMap.proj i).comp E.subtype
  have no_kernel : ∀ w : I → ℂ, w ∈ E → (∑ i, w i) = 0 → w = 0 := by
    intro w hw hs
    have he : response *ᵥ w = μ • w := Module.End.mem_eigenspace_iff.mp hw
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hi' : w i ≠ 0 := hi
    have hrow : ∀ j, ((baseDiagonal j : ℂ) - μ) * w j = 0 := by
      intro j
      have hj := congrFun he j
      rw [response_mulVec,hs,add_zero] at hj
      change (baseDiagonal j : ℂ) * w j = μ * w j at hj
      linear_combination hj
    have hμ : μ = baseDiagonal i := (sub_eq_zero.mp ((mul_eq_zero.mp (hrow i)).resolve_right hi')).symm
    have hother : ∀ j, j ≠ i → w j = 0 := by
      intro j hji
      apply (mul_eq_zero.mp (hrow j)).resolve_left
      apply sub_ne_zero.mpr
      rw [hμ]
      intro h
      exact hji (baseDiagonal_injective (Complex.ofReal_injective h))
    have hsum : (∑ j, w j) = w i := Finset.sum_eq_single i (fun j _ hji => hother j hji) (by simp)
    exact hi' (hsum.symm.trans hs)
  have hinj : Function.Injective evaluation := by
    intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply no_kernel (x.val - y.val) (E.sub_mem x.property y.property)
    change (∑ i : I, (x.val i - y.val i)) = 0
    rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa [evaluation,LinearMap.sum_apply] using hxy
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj

theorem offdiagonal_one {i j : I} (h : i ≠ j) : response (I := I) i j = 1 := by
  simp [response,h,Matrix.vecMulVec]

theorem response_transpose : (response (I := I)).transpose = response := by
  ext i j
  by_cases h : i = j
  · subst j; rfl
  · simp [response,Matrix.transpose_apply,h,Ne.symm h,Matrix.vecMulVec]

noncomputable def mass (μ : ℝ) : Matrix I I ℂ := (μ : ℂ) • CFC.sqrt response
noncomputable def coefficient (μ v : ℝ) : Matrix I I ℂ :=
  ((2 * μ / v^2 : ℝ) : ℂ) • CFC.sqrt response

theorem sqrt_symmetric : (CFC.sqrt (response (I := I))).transpose = CFC.sqrt response := by
  have hN := (response_posDef (I := I)).posSemidef.nonneg
  have hS := (CFC.sqrt_nonneg (response (I := I))).posSemidef
  have ht := hS.transpose.nonneg
  apply Eq.symm
  apply (CFC.sqrt_eq_iff _ _ hN ht).mpr
  rw [←Matrix.transpose_mul,CFC.sqrt_mul_sqrt_self (response (I := I)),response_transpose]

theorem mass_symmetric (μ : ℝ) : (mass (I := I) μ).transpose = mass μ := by
  simp only [mass,Matrix.transpose_smul,sqrt_symmetric]

theorem common_higgs_fixation (μ v : ℝ) (hv : 0 < v) :
    (((v^2/2 : ℝ) : ℂ) • coefficient (I := I) μ v) = mass μ := by
  unfold coefficient mass
  rw [smul_smul]
  congr 1
  push_cast
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hv
  field_simp

theorem mass_response (μ : ℝ) :
    (mass (I := I) μ).conjTranspose * mass μ = (μ^2 : ℂ) • response := by
  have hS := (CFC.sqrt_nonneg (response (I := I))).isSelfAdjoint.star_eq
  have hN := (response_posDef (I := I)).posSemidef.nonneg
  change star (mass μ) * mass μ = _
  simp only [mass,star_smul,Complex.star_def,Complex.conj_ofReal,hS,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [CFC.sqrt_mul_sqrt_self (response (I := I))]
  congr 1
  ring

theorem row_radius (i : I) :
    ∑ j ∈ Finset.univ.erase i, ‖response (I := I) i j‖ = (Fintype.card I - 1 : ℕ) := by
  have h : ∀ j ∈ Finset.univ.erase i, ‖response (I := I) i j‖ = 1 := by
    intro j hj
    rw [offdiagonal_one (Ne.symm (Finset.ne_of_mem_erase hj)),norm_one]
  simp only [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,nsmul_eq_mul,mul_one]

theorem eigenvalue_upper (j : I) : (response_posDef (I := I)).1.eigenvalues j ≤ 2 * Fintype.card I := by
  let H := (response_posDef (I := I)).1
  have hs : (H.eigenvalues j : ℂ) ∈ spectrum ℂ (response (I := I)) :=
    spectrum.algebraMap_mem ℂ (H.eigenvalues_mem_spectrum_real j)
  have he : Module.End.HasEigenvalue (Matrix.toLin' (response (I := I))) (H.eigenvalues j : ℂ) := by
    apply Module.End.HasEigenvalue.of_mem_spectrum
    rwa [Matrix.spectrum_toLin']
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall,dist_eq_norm,row_radius] at hi
  have hd : response (I := I) i i = ((baseDiagonal i + 1 : ℝ) : ℂ) := by simp [response,Matrix.vecMulVec]
  rw [hd] at hi
  have hr := Complex.abs_re_le_norm ((H.eigenvalues j : ℂ) - ((baseDiagonal i + 1 : ℝ) : ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  have hbound := (abs_le.mp (hr.trans hi)).2
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hsub : ((Fintype.card I - 1 : ℕ) : ℝ) = Fintype.card I - 1 := by
    norm_cast
  have hbase : baseDiagonal i ≤ Fintype.card I := by
    unfold baseDiagonal
    exact_mod_cast Nat.succ_le_of_lt (Fintype.equivFin I i).isLt
  change H.eigenvalues j ≤ _
  linarith

end PrimitiveStanding.NeutralResponse
