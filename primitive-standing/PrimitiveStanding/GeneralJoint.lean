import PrimitiveStanding.ArchitectureBounds
import PrimitiveStanding.Transport
import Mathlib.SetTheory.Cardinal.Basic

/-! Exact general hypothesis packages of Def.3.4 and Theorems 3.5–3.8,
DOI 22877229, pp.9–11, SHA256 dec4b1c… . Companion contracts and the
original TeX were read before construction. The target predicate is fixed
independently. Reception here means SOME minimal live support, rather than
the stronger every-triangle assumption used by the uniform physical family.
Cardinal-valued lower bounds include infinite occurrence carriers. -/
namespace PrimitiveStanding.GeneralJoint
noncomputable section
universe u v
variable {B : Type v} [AddCommGroup B]

abbrev Target (B : Type v) [AddCommGroup B] :=
  (I : Type u) → PhaseQuotient I B → Prop

def On (A : Target.{u} B) {I : Type u} (q : PhaseQuotient I B) (S : Set I) : Prop :=
  A S (restrict (fun s : S => s.val) q)

def Minimal (A : Target.{u} B) {I : Type u} (q : PhaseQuotient I B) : Prop :=
  A I q ∧ ∀ S : Set I, S ⊂ Set.univ → ¬On A q S

/-- Exactly Def.3.4's three separate domain assertions. No count conclusion. -/
structure Reception (A : Target.{u} B) : Prop where
  nonvacuity : ∀ {I} (q : PhaseQuotient I B), A I q → Live q
  witness : ∀ {I} (q : PhaseQuotient I B), A I q →
    ∃ S : Set I, MinimalLive (restrict (fun s : S => s.val) q) ∧ On A q S
  inhabited : ∃ (I : Type u) (q : PhaseQuotient I B), A I q

theorem three_of_full_subset {I : Type u} {S : Set I}
    (hs : S = Set.univ) (ht : ThreePositions S) : ThreePositions I := by
  obtain ⟨e⟩ := ht
  refine ⟨Equiv.ofBijective (fun i => (e i).val)
    ⟨Subtype.val_injective.comp e.injective,?_⟩⟩
  intro x
  have hx : x ∈ S := hs.symm ▸ Set.mem_univ x
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem minimal_iff_three (A : Target.{u} B) (h : Reception A)
    {I : Type u} (q : PhaseQuotient I B) (ha : A I q) :
    Minimal A q ↔ ThreePositions I := by
  constructor
  · intro hm
    obtain ⟨S,hl,hs⟩ := h.witness q ha
    have heq : S = Set.univ := by
      by_contra hn
      exact hm.2 S (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,hn⟩) hs
    exact three_of_full_subset heq (minimal_live_three _ hl)
  · intro ht
    exact ⟨ha,fun S hs had =>
      (three_minimal_live q (h.nonvacuity q ha) ht).2 S hs (h.nonvacuity _ had)⟩

theorem cardinal_lower {I : Type u} (ht : ContainsTriple I) :
    (3 : Cardinal.{u}) ≤ Cardinal.mk I := by
  obtain ⟨f,hf⟩ := ht
  have h := Cardinal.mk_le_of_injective
    (hf.comp (Equiv.ulift : ULift.{u} (Fin 3) ≃ Fin 3).injective)
  simpa using h

theorem adequate_lower (A : Target.{u} B) (h : Reception A)
    {I : Type u} (q : PhaseQuotient I B) (ha : A I q) :
    (3 : Cardinal.{u}) ≤ Cardinal.mk I := by
  obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp (h.nonvacuity q ha)
  exact cardinal_lower ⟨tripleMap a b c,tripleMap_injective (live_reader_distinct q ht)⟩

theorem ordinary_capacity_least (hB : ∃ z : B, z ≠ 0) :
    (∃ I : Type u, Capacity I B ∧ Cardinal.mk I = 3) ∧
    ∀ I : Type u, Capacity I B → (3 : Cardinal.{u}) ≤ Cardinal.mk I := by
  refine ⟨⟨ULift.{u} (Fin 3),?_,by simp⟩,?_⟩
  · exact capacity_iff.mpr ⟨hB,⟨ULift.up,ULift.up_injective⟩⟩
  · intro I hi
    exact cardinal_lower (capacity_iff.mp hi).2

theorem reversal_capacity_least (hB : ∃ z : B, z+z ≠ 0) :
    (∃ I : Type u, ReversalCapacity I B ∧ Cardinal.mk I = 3) ∧
    ∀ I : Type u, ReversalCapacity I B → (3 : Cardinal.{u}) ≤ Cardinal.mk I := by
  refine ⟨⟨ULift.{u} (Fin 3),?_,by simp⟩,?_⟩
  · exact reversal_capacity_iff.mpr ⟨hB,⟨ULift.up,ULift.up_injective⟩⟩
  · intro I hi
    exact cardinal_lower (reversal_capacity_iff.mp hi).2

theorem attained_three (A : Target.{u} B) (h : Reception A) :
    ∃ (I : Type u) (q : PhaseQuotient I B), A I q ∧ ThreePositions I := by
  obtain ⟨I,q,ha⟩ := h.inhabited
  obtain ⟨S,hl,hs⟩ := h.witness q ha
  exact ⟨S,restrict (fun s : S => s.val) q,hs,minimal_live_three _ hl⟩

/-- The least cardinal is attained; Nat.card's value on infinity is not used. -/
theorem least_cardinality (A : Target.{u} B) (h : Reception A) :
    (∃ (I : Type u) (q : PhaseQuotient I B), A I q ∧ Cardinal.mk I = 3) ∧
    ∀ (I : Type u) (q : PhaseQuotient I B), A I q → 3 ≤ Cardinal.mk I := by
  constructor
  · obtain ⟨I,q,ha,⟨e⟩⟩ := attained_three A h
    exact ⟨I,q,ha,by
      simpa using Cardinal.mk_congr (e.symm.trans
        (Equiv.ulift.symm : Fin 3 ≃ ULift.{u} (Fin 3)))⟩
  · exact fun I q ha => adequate_lower A h q ha

/-- Prop.3.6, for any class; no compression/restriction map is required. -/
theorem minimum_of_bounds (P : Type u → Prop)
    (positive : ∃ I, P I ∧ Cardinal.mk I = 3)
    (excludes : ∀ I, P I → ¬Cardinal.mk I < 3) :
    (∃ I, P I ∧ Cardinal.mk I = 3) ∧ ∀ I, P I → 3 ≤ Cardinal.mk I :=
  ⟨positive,fun I hi => le_of_not_gt (excludes I hi)⟩

/-- Theorem 3.7's exact bijection-invariance/one-positive hypothesis package. -/
theorem capacity_minimal_iff_three (P : Type u → Prop)
    (invariant : ∀ {I J}, Nonempty (I ≃ J) → (P I ↔ P J))
    (obstruction : ∀ I, P I → ReversalCapacity I B)
    (positive : ∃ I, ThreePositions I ∧ P I) (I : Type u) :
    ArchitectureBounds.Primitive P I ↔ ThreePositions I := by
  apply ArchitectureBounds.primitive_iff_three
  · intro J hj
    exact (reversal_capacity_iff.mp (obstruction J hj)).2
  · intro J hj
    obtain ⟨K,⟨e⟩,hk⟩ := positive
    obtain ⟨f⟩ := hj
    exact (invariant ⟨e.symm.trans f⟩).mp hk

/-- Theorem 3.8's original-certificate route. Original is supplied as its
own predicate; the bridge is minimality for the original work, not n=3. -/
theorem original_closed_iff (A : Target.{u} B) (h : Reception A)
    (Original : ℕ → Prop)
    (noSurplus : ∀ n, Original n → ∃ (I : Type u) (q : PhaseQuotient I B),
      Nat.card I = n ∧ Minimal A q)
    (positive : Original 3) (n : ℕ) : Original n ↔ n = 3 := by
  constructor
  · intro hc
    obtain ⟨I,q,hn,hm⟩ := noSurplus n hc
    exact hn.symm.trans (three_positions_card ((minimal_iff_three A h q hm.1).mp hm))
  · rintro rfl
    exact positive

/-- The alternate minimum-cardinality route in Theorem 3.8. -/
theorem original_closed_iff_minimum (Original : ℕ → Prop) (P : Type u → Prop)
    (positive : Original 3)
    (bounds : (∃ I, P I ∧ Cardinal.mk I = 3) ∧ ∀ I, P I → 3 ≤ Cardinal.mk I)
    (identified : ∀ n, Original n → (∃ I, P I ∧ Cardinal.mk I = n) ∧
      ∀ I, P I → (n : Cardinal.{u}) ≤ Cardinal.mk I) (n : ℕ) :
    Original n ↔ n = 3 := by
  constructor
  · intro hc
    obtain ⟨⟨I,hi,hn⟩,least⟩ := identified n hc
    obtain ⟨J,hj,hj3⟩ := bounds.1
    have hlo : (3 : Cardinal.{u}) ≤ n := hn ▸ bounds.2 I hi
    have hhi : (n : Cardinal.{u}) ≤ 3 := hj3 ▸ least J hj
    exact_mod_cast le_antisymm hhi hlo
  · rintro rfl
    exact positive

end
end PrimitiveStanding.GeneralJoint
