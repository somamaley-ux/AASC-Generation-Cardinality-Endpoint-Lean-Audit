import PrimitiveStanding.Capacity

/-! The inclusion-minimal capacity clauses of Theorem 3.2, and the
architecture argument underlying Theorem 3.7. There is no finiteness
premise. Positive reception and the independent capacity obstruction
are kept separate; no minimality or exact-cardinality fact is assumed. -/
namespace PrimitiveStanding.ArchitectureBounds
universe u v

def Primitive (P : Type u → Prop) (I : Type u) : Prop :=
  P I ∧ ∀ S : Set I, S ⊂ Set.univ → ¬P S

theorem primitive_iff_three (P : Type u → Prop)
    (obstruction : ∀ J, P J → ContainsTriple J)
    (positive : ∀ J, ThreePositions J → P J) (I : Type u) :
    Primitive P I ↔ ThreePositions I := by
  classical
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨f,hf⟩ := obstruction I hp
    let e := Equiv.ofInjective f hf
    have hfull : Set.range f = Set.univ := by
      by_contra hn
      exact hm (Set.range f) (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,hn⟩)
        (positive _ ⟨e⟩)
    refine ⟨Equiv.ofBijective f ⟨hf,?_⟩⟩
    intro x
    have hx : x ∈ Set.range f := hfull.symm ▸ Set.mem_univ x
    exact hx
  · intro h3
    refine ⟨positive I h3,?_⟩
    intro S hS hp
    obtain ⟨f,hf⟩ := obstruction S hp
    have hsurj := three_injective_surjective h3 (fun i => (f i).val)
      (Subtype.val_injective.comp hf)
    have heq : S = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i,rfl⟩ := hsurj x
      exact (f i).property
    exact hS.ne heq

theorem ordinary_capacity_minimal (B : Type v) [AddCommGroup B] (hB : ∃ z : B, z ≠ 0)
    (I : Type u) : Primitive (fun J => Capacity J B) I ↔ ThreePositions I := by
  apply primitive_iff_three
  · intro J h
    exact (capacity_iff.mp h).2
  · intro J h
    obtain ⟨e⟩ := h
    exact capacity_iff.mpr ⟨hB,⟨e,e.injective⟩⟩

theorem reversal_capacity_minimal (B : Type v) [AddCommGroup B] (hB : ∃ z : B, z+z ≠ 0)
    (I : Type u) : Primitive (fun J => ReversalCapacity J B) I ↔ ThreePositions I := by
  apply primitive_iff_three
  · intro J h
    exact (reversal_capacity_iff.mp h).2
  · intro J h
    obtain ⟨e⟩ := h
    exact reversal_capacity_iff.mpr ⟨hB,⟨e,e.injective⟩⟩

end PrimitiveStanding.ArchitectureBounds
