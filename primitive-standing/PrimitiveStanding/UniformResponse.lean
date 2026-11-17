import PrimitiveStanding.PhaseWitness
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Count-open charged response family from 22877229, PDF pp.14–16.
Research Companion occurrence SEP26-D032754DF705D74423 and the exact TeX
pj:all-live / pj:phase-receipt were consulted before construction. -/
namespace PrimitiveStanding.UniformResponse
open Matrix ComplexConjugate
open scoped MatrixOrder ComplexOrder
universe u
variable {I : Type u}

noncomputable def phaseExp (x : Phase) : ℂ := (AddCircle.toCircle x : ℂ)
@[simp] theorem phaseExp_zero : phaseExp 0 = 1 := by simp [phaseExp]
theorem phaseExp_add (x y : Phase) : phaseExp (x+y) = phaseExp x * phaseExp y := by
  simp [phaseExp,AddCircle.toCircle_add]
theorem phaseExp_neg (x : Phase) : phaseExp (-x) = conj (phaseExp x) := by
  simp only [phaseExp,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
@[simp] theorem norm_phaseExp (x : Phase) : ‖phaseExp x‖ = 1 := Circle.norm_coe _
theorem phaseExp_injective : Function.Injective phaseExp :=
  Circle.coe_injective.comp (AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0))

noncomputable def response [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ) :
    Matrix I I ℂ := fun i j => if i = j then (d i : ℂ) else phaseExp (c.val i j)

@[simp] theorem response_diagonal [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ) (i : I) :
    response c d i i = d i := by simp [response]

theorem response_offdiagonal [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    {i j : I} (h : i ≠ j) : response c d i j = phaseExp (c.val i j) := by simp [response,h]

theorem response_hermitian [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ) :
    (response c d).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp only [response_offdiagonal c d h,response_offdiagonal c d (Ne.symm h)]
    rw [skew c j i,phaseExp_neg]
    simp

def occurrence [DecidableEq I] (i : I) : Matrix I I ℂ := Matrix.single i i 1

theorem pair_trace [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (i j : I) (h : i ≠ j) :
    Matrix.trace (occurrence i * response c d * occurrence j * response c d) = 1 := by
  have formula : Matrix.trace (occurrence i * response c d * occurrence j * response c d) =
      response c d i j * response c d j i := by
    simp only [occurrence,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
    simp [Matrix.mul_apply,Matrix.single,ite_and]
  rw [formula,response_offdiagonal c d h,response_offdiagonal c d (Ne.symm h),
    ←phaseExp_add]
  rw [skew c j i,add_neg_cancel,phaseExp_zero]

theorem triangle_trace [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    {a b k : I} (h : a ≠ b ∧ a ≠ k ∧ b ≠ k) :
    Matrix.trace (occurrence a * response c d * occurrence b * response c d *
      occurrence k * response c d) = phaseExp (triangle a b k c) := by
  have formula : Matrix.trace (occurrence a * response c d * occurrence b * response c d *
      occurrence k * response c d) = response c d a b * response c d b k * response c d k a := by
    simp only [occurrence,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
    simp [Matrix.mul_apply,Matrix.single,ite_and,mul_assoc]
  rw [formula,response_offdiagonal c d h.1,response_offdiagonal c d h.2.2,
    response_offdiagonal c d (Ne.symm h.2.1)]
  change _ = phaseExp (c.val a b + c.val b k + c.val k a)
  rw [phaseExp_add,phaseExp_add]

theorem radius_eq [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ) (i : I) :
    ∑ j ∈ Finset.univ.erase i, ‖response c d i j‖ = (Fintype.card I - 1 : ℕ) := by
  have h : ∀ j ∈ Finset.univ.erase i, ‖response c d i j‖ = 1 := by
    intro j hj
    rw [response_offdiagonal c d (Ne.symm (Finset.ne_of_mem_erase hj)),norm_phaseExp]
  simp only [Finset.sum_congr rfl h,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,nsmul_eq_mul,mul_one]

/-- Gershgorin plus the Hermitian spectral theorem proves strict positivity
at arbitrary finite cardinality; no positivity certificate is supplied. -/
theorem response_posDef [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (hd : ∀ i, ((Fintype.card I - 1 : ℕ) : ℝ) < d i) : (response c d).PosDef := by
  let H := response_hermitian c d
  apply H.posDef_iff_eigenvalues_pos.mpr
  intro j
  have hs : (H.eigenvalues j : ℂ) ∈ spectrum ℂ (response c d) :=
    spectrum.algebraMap_mem ℂ (H.eigenvalues_mem_spectrum_real j)
  have he : Module.End.HasEigenvalue (Matrix.toLin' (response c d)) (H.eigenvalues j : ℂ) := by
    apply Module.End.HasEigenvalue.of_mem_spectrum
    rwa [Matrix.spectrum_toLin']
  obtain ⟨i,hi⟩ := eigenvalue_mem_ball he
  rw [Metric.mem_closedBall,dist_eq_norm,response_diagonal,radius_eq] at hi
  have hr := Complex.abs_re_le_norm ((H.eigenvalues j : ℂ) - (d i : ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  have := (abs_le.mp (hr.trans hi)).1
  linarith [hd i]

noncomputable def yukawa [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ) :
    Matrix I I ℂ := CFC.sqrt (response c d)

theorem yukawa_response [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (hd : ∀ i, ((Fintype.card I - 1 : ℕ) : ℝ) < d i) :
    yukawa c d * (yukawa c d).conjTranspose = response c d := by
  have hp := (response_posDef c d hd).posSemidef.nonneg
  change CFC.sqrt (response c d) * star (CFC.sqrt (response c d)) = response c d
  rw [(CFC.sqrt_nonneg (response c d)).isSelfAdjoint.star_eq]
  exact CFC.sqrt_mul_sqrt_self (response c d)

theorem yukawa_isUnit [Fintype I] [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (hd : ∀ i, ((Fintype.card I - 1 : ℕ) : ℝ) < d i) : IsUnit (yukawa c d) := by
  have hp := (response_posDef c d hd).isStrictlyPositive
  exact (CFC.isUnit_sqrt_iff (response c d)).mpr hp.isUnit

/-- Equality of the actual distinct-occurrence intrinsic loop responses
determines exactly the input rephasing class, at any finite multiplicity. -/
theorem loop_responses_faithful [Fintype I] [DecidableEq I]
    (c c' : Cochain I Phase) (d : I → ℝ)
    (h : ∀ a b k, a ≠ b ∧ a ≠ k ∧ b ≠ k →
      Matrix.trace (occurrence a * response c d * occurrence b * response c d * occurrence k * response c d) =
      Matrix.trace (occurrence a * response c' d * occurrence b * response c' d * occurrence k * response c' d)) :
    phaseClass c = phaseClass c' := by
  apply triangleReader_injective
  funext a b k
  change triangle a b k c = triangle a b k c'
  by_cases hd : a ≠ b ∧ a ≠ k ∧ b ≠ k
  · apply phaseExp_injective
    simpa only [triangle_trace c d hd,triangle_trace c' d hd] using h a b k hd
  · have hr : a = b ∨ b = k ∨ a = k := by tauto
    rw [triangle_eq_zero_of_repeat c a b k hr,triangle_eq_zero_of_repeat c' a b k hr]

/-- A proof-local enumeration supplies source-compatible separated diagonal
parameters; it is not retained as a physical mass ordering or selector. -/
noncomputable def chosenDiagonal [Fintype I] (i : I) : ℝ :=
  3 * Fintype.card I * ((Fintype.equivFin I i).val + 1)

theorem chosenDiagonal_admissible [Fintype I] (i : I) :
    ((Fintype.card I - 1 : ℕ) : ℝ) < chosenDiagonal i := by
  have hN : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr (Nonempty.intro i)
  have hi : (0 : ℝ) ≤ (Fintype.equivFin I i).val := by positivity
  have hn : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  unfold chosenDiagonal
  nlinarith

theorem chosen_response_posDef [Fintype I] [DecidableEq I] (c : Cochain I Phase) :
    (response c chosenDiagonal).PosDef := response_posDef c chosenDiagonal chosenDiagonal_admissible

/-- A joint charged-sector receipt for every input quotient class. All pair
responses and the Yukawa equation use this same c,d,Y, rather than independent
witnesses. Neutral propagation, spectral simplicity and licensing are additional
obligations, so this theorem is not named a P0 receipt. -/
theorem charged_receipt [Fintype I] [DecidableEq I] [Nonempty I]
    (q : PhaseQuotient I Phase) :
    ∃ (c : Cochain I Phase) (d : I → ℝ) (Y : Matrix I I ℂ),
      phaseClass c = q ∧ (response c d).PosDef ∧ IsUnit Y ∧
      Y * Y.conjTranspose = response c d ∧
      (∀ i j, i ≠ j →
        Matrix.trace (occurrence i * response c d * occurrence j * response c d) = 1) ∧
      (∀ a b k, a ≠ b ∧ a ≠ k ∧ b ≠ k →
        Matrix.trace (occurrence a * response c d * occurrence b * response c d *
          occurrence k * response c d) = phaseExp (triangleReader a b k q)) := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := Phase)).range q
  change phaseClass c = q at hc
  refine ⟨c,chosenDiagonal,yukawa c chosenDiagonal,hc,chosen_response_posDef c,
    yukawa_isUnit c chosenDiagonal chosenDiagonal_admissible,
    yukawa_response c chosenDiagonal chosenDiagonal_admissible,pair_trace c chosenDiagonal,?_⟩
  intro a b k hd
  rw [←hc,triangleReader_class]
  exact triangle_trace c chosenDiagonal hd

end PrimitiveStanding.UniformResponse
