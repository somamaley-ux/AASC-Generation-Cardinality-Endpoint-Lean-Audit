import PrimitiveStanding.IntrinsicProjectors
import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.Data.Matrix.Basis

/-! Theorem 4.2's algebra-generation argument. The simple response supplies
its spectral projections by polynomial interpolation; the second response
supplies all off-diagonal matrix units. This is a theorem, not a field in
the receiving packet. -/
namespace PrimitiveStanding.MatrixGeneration
open Matrix Polynomial
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def selector (a : I → ℂ) (i : I) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, C ((a i - a j)⁻¹) * (X - C (a j))

theorem selector_eval (a : I → ℂ) (ha : Function.Injective a) (i j : I) :
    (selector a i).eval (a j) = if j = i then 1 else 0 := by
  classical
  by_cases h : j = i
  · subst j
    simp only [selector,eval_prod,eval_mul,eval_C,eval_sub,eval_X,ite_true]
    apply Finset.prod_eq_one
    intro k hk
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun e =>
      (Finset.mem_erase.mp hk).1 (ha e).symm))
  · rw [if_neg h]
    simp only [selector,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ j⟩)
    simp

theorem aeval_diagonal (a : I → ℂ) (p : Polynomial ℂ) :
    aeval (Matrix.diagonal a) p = Matrix.diagonal (fun i => p.eval (a i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add,hp,hq,Matrix.diagonal_add]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial,Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_pow,Matrix.diagonal_mul_diagonal,Polynomial.eval_monomial]
    rfl

theorem occurrence_mem (a : I → ℂ) (ha : Function.Injective a) (i : I) :
    UniformResponse.occurrence i ∈ Algebra.adjoin ℂ {Matrix.diagonal a} := by
  have h := Polynomial.aeval_mem_adjoin_singleton ℂ (Matrix.diagonal a) (p := selector a i)
  rw [aeval_diagonal] at h
  simpa only [selector_eval a ha,IntrinsicProjectors.occurrence_diagonal] using h

theorem sandwich (B : Matrix I I ℂ) (i j : I) :
    UniformResponse.occurrence i * B * UniformResponse.occurrence j =
      B i j • Matrix.single i j (1 : ℂ) := by
  rw [IntrinsicProjectors.occurrence_diagonal,IntrinsicProjectors.occurrence_diagonal]
  ext k l
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,Matrix.single]
  by_cases hk : k = i <;> by_cases hl : l = j <;> simp_all [eq_comm]

/-- No cardinality, rank or generation property is supplied as a premise. -/
theorem full_algebra (a : I → ℂ) (ha : Function.Injective a) (B : Matrix I I ℂ)
    (hB : ∀ i j, i ≠ j → B i j ≠ 0) :
    Algebra.adjoin ℂ ({Matrix.diagonal a,B} : Set (Matrix I I ℂ)) = ⊤ := by
  let S := Algebra.adjoin ℂ ({Matrix.diagonal a,B} : Set (Matrix I I ℂ))
  have hP (i : I) : UniformResponse.occurrence i ∈ S :=
    Algebra.adjoin_mono (by simp : ({Matrix.diagonal a} : Set (Matrix I I ℂ)) ⊆ {Matrix.diagonal a,B})
      (occurrence_mem a ha i)
  have hBM : B ∈ S := Algebra.subset_adjoin (by simp)
  have hE (i j : I) : Matrix.single i j (1 : ℂ) ∈ S := by
    by_cases hij : i = j
    · subst j
      exact hP i
    · have h := S.smul_mem (r := (B i j)⁻¹) (S.mul_mem (S.mul_mem (hP i) hBM) (hP j))
      rw [sandwich,smul_smul,inv_mul_cancel₀ (hB i j hij),one_smul] at h
      exact h
  apply top_unique
  intro M _
  change M ∈ S
  rw [Matrix.matrix_eq_sum_single M]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  simpa using S.smul_mem (r := M i j) (hE i j)

end
end PrimitiveStanding.MatrixGeneration
