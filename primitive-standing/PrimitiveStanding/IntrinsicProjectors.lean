import PrimitiveStanding.UniformResponse

/-! Intrinsic occurrence inventory in the actual diagonal response, source
pp.15–18, pj:phase-receipt and §4.4. The precise Companion contract and
full source pages were consulted. No candidate projection is discarded by
definition: commuting idempotents of rank one are proved exhaustive. -/
namespace PrimitiveStanding.IntrinsicProjectors
open Matrix
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem offdiagonal_zero_of_commute (a : I → ℂ) (ha : Function.Injective a)
    (P : Matrix I I ℂ) (hc : Commute P (Matrix.diagonal a)) {i j : I} (hij : i ≠ j) :
    P i j = 0 := by
  have h := congrFun (congrFun hc.eq i) j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  have hz : P i j * (a j - a i) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (fun h => hij (ha h.symm)))

theorem commuting_matrix_diagonal (a : I → ℂ) (ha : Function.Injective a)
    (P : Matrix I I ℂ) (hc : Commute P (Matrix.diagonal a)) :
    P = Matrix.diagonal (fun i => P i i) := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h,offdiagonal_zero_of_commute a ha P hc h]

theorem rank_one_inventory (a : I → ℂ) (ha : Function.Injective a)
    (P : Matrix I I ℂ) (hc : Commute P (Matrix.diagonal a))
    (hp : P * P = P) (hr : P.rank = 1) :
    ∃ k, P = UniformResponse.occurrence k := by
  classical
  have hd := commuting_matrix_diagonal a ha P hc
  have hvals : ∀ i, P i i = 0 ∨ P i i = 1 := by
    intro i
    have he := congrFun (congrFun hp i) i
    rw [hd,Matrix.diagonal_mul_diagonal] at he
    simp only [Matrix.diagonal_apply_eq] at he
    have hz : P i i * (P i i - 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hcard : Fintype.card {i // P i i ≠ 0} = 1 := by
    rw [hd,Matrix.rank_diagonal] at hr
    exact hr
  obtain ⟨k,hk⟩ := Fintype.card_eq_one_iff.mp hcard
  refine ⟨k.val,?_⟩
  have hk1 : P k.val k.val = 1 := (hvals k.val).resolve_left k.property
  have hother : ∀ i, i ≠ k.val → P i i = 0 := by
    intro i hi
    by_contra hn
    have hh := congrArg Subtype.val (hk ⟨i,hn⟩)
    exact hi hh
  trans Matrix.diagonal (fun i => P i i)
  · exact hd
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = k.val
    · subst i; simp [UniformResponse.occurrence,Matrix.single,hk1]
    · simp [UniformResponse.occurrence,Matrix.single,Ne.symm hi,hother i hi]
  · simp [hij,UniformResponse.occurrence,Matrix.single]
    intro hki hkj
    exact hij (hki.symm.trans hkj)

omit [Fintype I] in
theorem occurrence_diagonal (i : I) : UniformResponse.occurrence i =
    Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    by_cases hjk : j = k <;>
    simp_all [UniformResponse.occurrence,Matrix.single,Matrix.diagonal,eq_comm]

theorem occurrence_rank (i : I) : (UniformResponse.occurrence i).rank = 1 := by
  rw [occurrence_diagonal,Matrix.rank_diagonal]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨i,by simp⟩,?_⟩
  intro j
  apply Subtype.ext
  have hj := j.property
  by_contra hn
  simp [hn] at hj

omit [Fintype I] in
theorem occurrence_hermitian (i : I) : (UniformResponse.occurrence i).IsHermitian := by
  change (Matrix.single i i (1 : ℂ)).conjTranspose = _
  rw [Matrix.conjTranspose_single]
  simp [UniformResponse.occurrence]

theorem occurrence_product (i j : I) :
    UniformResponse.occurrence i * UniformResponse.occurrence j =
      if i = j then UniformResponse.occurrence i else 0 := by
  rw [occurrence_diagonal,occurrence_diagonal,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    congr 1
    funext k
    by_cases hk : k = i <;> simp [hk]
  · rw [if_neg h]
    have hz : (fun k : I => (if k = i then (1 : ℂ) else 0) *
        (if k = j then 1 else 0)) = 0 := by
      funext k
      by_cases hk : k = i <;> by_cases hl : k = j <;> simp_all
    rw [hz]
    change Matrix.diagonal (fun _ : I => (0 : ℂ)) = 0
    exact Matrix.diagonal_zero

theorem occurrence_resolution : ∑ i : I, UniformResponse.occurrence i = 1 := by
  ext j k
  by_cases h : j = k
  · subst k
    simp [UniformResponse.occurrence,Matrix.single,Matrix.sum_apply]
  · simp [UniformResponse.occurrence,Matrix.single,Matrix.sum_apply,h]

theorem occurrence_commute (a : I → ℂ) (i : I) :
    Commute (UniformResponse.occurrence i) (Matrix.diagonal a) := by
  rw [occurrence_diagonal]
  change _ * _ = _ * _
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

/-- The inventory is defined by the manuscript's intrinsic equations;
the equivalence below exhausts it rather than defining it as an index set. -/
def Inventory (a : I → ℂ) := {P : Matrix I I ℂ // P.IsHermitian ∧ P*P = P ∧
  P.rank = 1 ∧ Commute P (Matrix.diagonal a)}

noncomputable def inventoryEquiv (a : I → ℂ) (ha : Function.Injective a) :
    I ≃ Inventory a where
  toFun i := ⟨UniformResponse.occurrence i,occurrence_hermitian i,
    by rw [occurrence_product,if_pos rfl],occurrence_rank i,occurrence_commute a i⟩
  invFun P := Classical.choose (rank_one_inventory a ha P.val P.property.2.2.2
    P.property.2.1 P.property.2.2.1)
  left_inv i := by
    let k := Classical.choose (rank_one_inventory a ha (UniformResponse.occurrence i)
      (occurrence_commute a i) (by rw [occurrence_product,if_pos rfl]) (occurrence_rank i))
    have h := Classical.choose_spec (rank_one_inventory a ha (UniformResponse.occurrence i)
      (occurrence_commute a i) (by rw [occurrence_product,if_pos rfl]) (occurrence_rank i))
    change k = i
    by_contra hn
    have hh := congrFun (congrFun h i) i
    simp [UniformResponse.occurrence,Matrix.single] at hh
    exact hn hh
  right_inv P := by
    apply Subtype.ext
    exact (Classical.choose_spec (rank_one_inventory a ha P.val P.property.2.2.2
      P.property.2.1 P.property.2.2.1)).symm

end PrimitiveStanding.IntrinsicProjectors
