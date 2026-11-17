import PrimitiveStanding.Comparison

/-! Pointwise support results from PDF pp.8–12 and 19–20. The matrix entries
3.2,3.3,3.9,5.1,5.4 were consulted before this construction. These are comparison
results; physical joint adequacy is not replaced by comparison liveness. -/
namespace PrimitiveStanding
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

theorem reader_repeat (q : PhaseQuotient I B) (a b c : I)
    (h : a = b ∨ b = c ∨ a = c) : triangleReader a b c q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  exact triangle_eq_zero_of_repeat x a b c h

theorem live_reader_distinct (q : PhaseQuotient I B) {a b c : I}
    (h : triangleReader a b c q + triangleReader a b c q ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro hab; exact h (by rw [reader_repeat q a b c (Or.inl hab)]; simp)
  constructor
  · intro hac; exact h (by rw [reader_repeat q a b c (Or.inr (Or.inr hac))]; simp)
  · intro hbc; exact h (by rw [reader_repeat q a b c (Or.inr (Or.inl hbc))]; simp)

def tripleMap (a b c : I) : Fin 3 → I := ![a,b,c]

theorem tripleMap_injective {a b c : I} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Function.Injective (tripleMap a b c) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tripleMap]

/-- Having three positions is a conclusion expressed by an actual bijection. -/
def ThreePositions (I : Type u) : Prop := Nonempty (Fin 3 ≃ I)

theorem three_positions_card (h : ThreePositions I) : Nat.card I = 3 := by
  obtain ⟨e⟩ := h
  simpa using (Nat.card_congr e).symm

/-- Every vertex lies in a live triangle, even in an infinite occurrence set.
No triangle selector or finite ambient bound is used. -/
theorem every_vertex_live_triangle (q : PhaseQuotient I B) (hq : Live q) (v : I) :
    ∃ a b c, (v = a ∨ v = b ∨ v = c) ∧
      triangleReader a b c q + triangleReader a b c q ≠ 0 := by
  classical
  obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hq
  by_cases h₁ : triangleReader v b c q + triangleReader v b c q ≠ 0
  · exact ⟨v,b,c,Or.inl rfl,h₁⟩
  by_cases h₂ : triangleReader v a c q + triangleReader v a c q ≠ 0
  · exact ⟨v,a,c,Or.inl rfl,h₂⟩
  by_cases h₃ : triangleReader v a b q + triangleReader v a b q ≠ 0
  · exact ⟨v,a,b,Or.inl rfl,h₃⟩
  push_neg at h₁ h₂ h₃
  apply (ht ?_).elim
  calc
    triangleReader a b c q + triangleReader a b c q =
        (triangleReader v b c q + triangleReader v b c q) -
        (triangleReader v a c q + triangleReader v a c q) +
        (triangleReader v a b q + triangleReader v a b q) := by
          rw [tetrahedral q v a b c]; abel
    _ = 0 := by rw [h₁,h₂,h₃]; simp

theorem live_on_triple (q : PhaseQuotient I B) {a b c : I}
    (ht : triangleReader a b c q + triangleReader a b c q ≠ 0) :
    LiveOn q {a,b,c} := by
  apply (live_iff_triangle _).mpr
  refine ⟨⟨a,by simp⟩,⟨b,by simp⟩,⟨c,by simp⟩,?_⟩
  simpa [reader_restrict] using ht

/-- Count-independent inclusion minimality, quantifying over every proper support. -/
def MinimalLive (q : PhaseQuotient I B) : Prop :=
  Live q ∧ ∀ S : Set I, S ⊂ Set.univ → ¬LiveOn q S

theorem minimal_live_three (q : PhaseQuotient I B) (hm : MinimalLive q) :
    ThreePositions I := by
  classical
  obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hm.1
  have hd := live_reader_distinct q ht
  have hs : ({a,b,c} : Set I) = Set.univ := by
    by_contra hn
    exact hm.2 {a,b,c} (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,hn⟩)
      (live_on_triple q ht)
  refine ⟨Equiv.ofBijective (tripleMap a b c) ⟨tripleMap_injective hd,?_⟩⟩
  intro x
  have hx : x ∈ ({a,b,c} : Set I) := hs.symm ▸ Set.mem_univ x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem three_injective_surjective (h : ThreePositions I) (f : Fin 3 → I)
    (hf : Function.Injective f) : Function.Surjective f := by
  obtain ⟨e⟩ := h
  have hg : Function.Injective (fun i => e.symm (f i)) := e.symm.injective.comp hf
  have hs := (Finite.surjective_of_injective hg)
  intro x
  obtain ⟨i,hi⟩ := hs (e.symm x)
  exact ⟨i,e.symm.injective hi⟩

theorem three_minimal_live (q : PhaseQuotient I B) (hq : Live q) (h : ThreePositions I) :
    MinimalLive q := by
  refine ⟨hq,?_⟩
  intro S hS hL
  obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp hL
  have hd := live_reader_distinct _ ht
  let f : Fin 3 → I := fun i => (tripleMap a b c i).val
  have hf : Function.Injective f := Subtype.val_injective.comp (tripleMap_injective hd)
  have hs := three_injective_surjective h f hf
  have heq : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,rfl⟩ := hs x
    exact (tripleMap a b c i).property
  exact hS.ne heq

theorem minimal_live_iff_three (q : PhaseQuotient I B) (hq : Live q) :
    MinimalLive q ↔ ThreePositions I :=
  ⟨minimal_live_three q, three_minimal_live q hq⟩

/-- Single-vertex indispensability for the fixed comparison class. This
equivalence is not asserted for an arbitrary physical joint predicate. -/
theorem deletion_minimal_iff_three (q : PhaseQuotient I B) (hq : Live q) :
    (∀ v : I, ¬LiveOn q {i | i ≠ v}) ↔ ThreePositions I := by
  classical
  constructor
  · intro hd
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hq
    have hdist := live_reader_distinct q ht
    refine ⟨Equiv.ofBijective (tripleMap a b c) ⟨tripleMap_injective hdist,?_⟩⟩
    intro x
    by_cases ha : x = a
    · exact ⟨0,ha.symm⟩
    by_cases hb : x = b
    · exact ⟨1,hb.symm⟩
    by_cases hc : x = c
    · exact ⟨2,hc.symm⟩
    apply (hd x ?_).elim
    apply (live_iff_triangle _).mpr
    refine ⟨⟨a,Ne.symm ha⟩,⟨b,Ne.symm hb⟩,⟨c,Ne.symm hc⟩,?_⟩
    simpa only [reader_restrict] using ht
  · intro hthree v
    apply (three_minimal_live q hq hthree).2
    exact Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,by
      intro h
      have hv : v ∈ ({i : I | i ≠ v} : Set I) := h.symm ▸ Set.mem_univ v
      exact hv rfl⟩

/-- No finiteness premise: this proves the infinite case by the same argument. -/
theorem no_infinite_minimal_live [Infinite I] (q : PhaseQuotient I B) : ¬MinimalLive q := by
  intro hm
  obtain ⟨e⟩ := minimal_live_three q hm
  letI : Finite I := Finite.of_equiv (Fin 3) e
  exact not_finite I

/-- A preassignment here is explicitly a *comparison* preassignment.
Its physical image receipt is constructed later in ClosedOccupation. -/
structure ComparisonAssignment (q : PhaseQuotient I B) where
  occupant : Fin 3 → I
  injective : Function.Injective occupant
  live : triangleReader (occupant 0) (occupant 1) (occupant 2) q +
    triangleReader (occupant 0) (occupant 1) (occupant 2) q ≠ 0

def ComparisonLiveUnion (q : PhaseQuotient I B) (x : I) : Prop :=
  ∃ a : ComparisonAssignment q, ∃ i, a.occupant i = x

theorem comparison_live_union_full (q : PhaseQuotient I B) (hq : Live q) :
    ∀ x, ComparisonLiveUnion q x := by
  intro x
  obtain ⟨a,b,c,hx,ht⟩ := every_vertex_live_triangle q hq x
  let a' : ComparisonAssignment q :=
    ⟨tripleMap a b c,tripleMap_injective (live_reader_distinct q ht),ht⟩
  refine ⟨a',?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem complete_comparison_assignment_three (q : PhaseQuotient I B) (hq : Live q)
    (a : ComparisonAssignment q)
    (covers : ∀ x, ComparisonLiveUnion q x → ∃ i, a.occupant i = x) : ThreePositions I := by
  exact ⟨Equiv.ofBijective a.occupant ⟨a.injective,fun x => covers x (comparison_live_union_full q hq x)⟩⟩

/-- Structural comparison endpoint only. Its source correspondence stops
before the P0 physical receipt and independently derived joint template. -/
theorem complete_comparison_iff_three (q : PhaseQuotient I B) (hq : Live q) :
    (∃ a : ComparisonAssignment q,
      ∀ x, ComparisonLiveUnion q x → ∃ i, a.occupant i = x) ↔ ThreePositions I := by
  constructor
  · rintro ⟨a,h⟩
    exact complete_comparison_assignment_three q hq a h
  · intro hthree
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hq
    let assignment : ComparisonAssignment q :=
      ⟨tripleMap a b c,tripleMap_injective (live_reader_distinct q ht),ht⟩
    refine ⟨assignment,fun x _ => ?_⟩
    exact three_injective_surjective hthree assignment.occupant assignment.injective x

end PrimitiveStanding
