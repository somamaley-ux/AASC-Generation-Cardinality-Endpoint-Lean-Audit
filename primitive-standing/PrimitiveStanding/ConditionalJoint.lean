import PrimitiveStanding.Supports

/-! A genuinely conditional structural theorem, matching the separation in
Definitions 3.4 and 6.1. The hypotheses are displayed in its theorem type.
No P0 instance, physical receipt, or manuscript endpoint is asserted here. -/
namespace PrimitiveStanding.ConditionalJoint
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

/-- The count-independent primitive necessity test over all proper supports. -/
def Primitive (Adequate : Set I → Prop) : Prop :=
  Adequate Set.univ ∧ ∀ S : Set I, S ⊂ Set.univ → ¬Adequate S

/-- This theorem becomes applicable to P0 only after its two physical bridges
are proved for the independently interpreted P0 predicate. Neither is an axiom. -/
theorem primitive_iff_three_under_uniform_receipt
    (q : PhaseQuotient I B) (hq : Live q) (Adequate : Set I → Prop)
    (nonvacuity : ∀ S, Adequate S → LiveOn q S)
    (uniformReceipt : ∀ a b c, triangleReader a b c q + triangleReader a b c q ≠ 0 →
      Adequate {a,b,c})
    (joint : Adequate Set.univ) :
    Primitive Adequate ↔ ThreePositions I := by
  constructor
  · intro hp
    apply minimal_live_three q
    refine ⟨hq,?_⟩
    intro S hS hLive
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp hLive
    have ht' : triangleReader a.val b.val c.val q + triangleReader a.val b.val c.val q ≠ 0 := by
      simpa only [reader_restrict] using ht
    have hsub : ({a.val,b.val,c.val} : Set I) ⊆ S := by
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact a.property
      · exact b.property
      · exact c.property
    have hproper : ({a.val,b.val,c.val} : Set I) ⊂ Set.univ :=
      Set.ssubset_of_subset_of_ssubset hsub hS
    exact hp.2 _ hproper (uniformReceipt _ _ _ ht')
  · intro hthree
    refine ⟨joint,?_⟩
    intro S hS hA
    exact (three_minimal_live q hq hthree).2 S hS (nonvacuity S hA)

end PrimitiveStanding.ConditionalJoint
