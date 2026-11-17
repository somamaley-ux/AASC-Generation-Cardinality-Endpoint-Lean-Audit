import PrimitiveStanding.Supports

namespace PrimitiveStanding
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

/-- A genuine edge cochain, used to construct witnesses rather than assume them. -/
noncomputable def singleEdge (a b : I) (hab : a ≠ b) (z : B) : Cochain I B := by
  classical
  refine ⟨fun i j => if i = a ∧ j = b then z else if i = b ∧ j = a then -z else 0, ?_⟩
  constructor
  · intro i
    dsimp only
    split_ifs <;> simp_all <;> aesop
  · intro i j
    dsimp only
    split_ifs <;> simp_all

theorem singleEdge_triangle {a b c : I} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (z : B) :
    triangle a b c (singleEdge a b h.1 z) = z := by
  classical
  simp [triangle,singleEdge,h.1,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2]

def ContainsTriple (I : Type u) : Prop := ∃ f : Fin 3 → I, Function.Injective f
def Capacity (I : Type u) (B : Type v) [AddCommGroup B] : Prop :=
  ∃ q : PhaseQuotient I B, q ≠ 0
def ReversalCapacity (I : Type u) (B : Type v) [AddCommGroup B] : Prop :=
  ∃ q : PhaseQuotient I B, Live q

theorem capacity_iff : Capacity I B ↔ (∃ z : B, z ≠ 0) ∧ ContainsTriple I := by
  classical
  constructor
  · rintro ⟨q,hq⟩
    have hh := (quotient_eq_zero_iff_triangles q).not.mp hq
    push_neg at hh
    obtain ⟨a,b,c,ht⟩ := hh
    have hd : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      constructor
      · intro h; exact ht (reader_repeat q a b c (Or.inl h))
      constructor
      · intro h; exact ht (reader_repeat q a b c (Or.inr (Or.inr h)))
      · intro h; exact ht (reader_repeat q a b c (Or.inr (Or.inl h)))
    exact ⟨⟨_,ht⟩,⟨tripleMap a b c,tripleMap_injective hd⟩⟩
  · rintro ⟨⟨z,hz⟩,⟨f,hf⟩⟩
    have hd : f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 :=
      ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (hf h),
       fun h => (by decide : (0 : Fin 3) ≠ 2) (hf h),
       fun h => (by decide : (1 : Fin 3) ≠ 2) (hf h)⟩
    refine ⟨phaseClass (singleEdge (f 0) (f 1) hd.1 z),?_⟩
    intro heq
    have := congrArg (triangleReader (f 0) (f 1) (f 2)) heq
    apply hz
    simpa [singleEdge_triangle hd] using this

theorem reversal_capacity_iff :
    ReversalCapacity I B ↔ (∃ z : B, z + z ≠ 0) ∧ ContainsTriple I := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hq
    exact ⟨⟨_,ht⟩,⟨tripleMap a b c,tripleMap_injective (live_reader_distinct q ht)⟩⟩
  · rintro ⟨⟨z,hz⟩,⟨f,hf⟩⟩
    have hd : f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 :=
      ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (hf h),
       fun h => (by decide : (0 : Fin 3) ≠ 2) (hf h),
       fun h => (by decide : (1 : Fin 3) ≠ 2) (hf h)⟩
    refine ⟨phaseClass (singleEdge (f 0) (f 1) hd.1 z),(live_iff_triangle _).mpr ?_⟩
    refine ⟨f 0,f 1,f 2,?_⟩
    simpa only [triangleReader_class,singleEdge_triangle hd] using hz

end PrimitiveStanding
