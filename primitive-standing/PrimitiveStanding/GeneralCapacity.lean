import PrimitiveStanding.GeneralTemplate

/-! The phase-independent capacity/template application following Thm.3.7.
Source contract general-capacity-source-contract.json and original pp.10–11
consulted. A realized CP-conserving value is not an argument selecting this
template. All injective capacity-eligible preassignments contribute to the
union. No finite bound is imposed on a candidate carrier. -/
namespace PrimitiveStanding.GeneralCapacity
open GeneralJoint
noncomputable section
universe u v
variable {B : Type v} [AddCommGroup B]
variable (P : Type u → Prop)
variable (invariant : ∀ {I J}, Nonempty (I ≃ J) → (P I ↔ P J))
variable (obstruction : ∀ I, P I → ReversalCapacity I B)
variable (positive : ∃ I, ThreePositions I ∧ P I)

include invariant positive in
theorem receives_three {I : Type u} (ht : ThreePositions I) : P I := by
  obtain ⟨J,⟨e⟩,hj⟩ := positive
  obtain ⟨f⟩ := ht
  exact (invariant ⟨e.symm.trans f⟩).mp hj

include P obstruction positive in
theorem coefficient : ∃ z : B, z+z ≠ 0 := by
  obtain ⟨I,_,hi⟩ := positive
  exact (reversal_capacity_iff.mp (obstruction I hi)).1

def target : Target.{u} B := fun I q => P I ∧ Live q

def uniform : GeneralTemplate.Uniform (target (B := B) P) where
  nonvacuity _ h := h.2
  receives q h := ⟨receives_three P invariant positive (minimal_live_three q h),h.1⟩

abbrev Role := GeneralTemplate.Role (target (B := B) P)
  (coefficient P obstruction positive) (uniform (B := B) P invariant positive)

def coordinate : Fin 3 ≃ Role P invariant obstruction positive :=
  GeneralTemplate.coordinate (target (B := B) P) (coefficient P obstruction positive)
    (uniform (B := B) P invariant positive)

include obstruction positive in
theorem least_cardinality :
    (∃ I, P I ∧ Cardinal.mk I = 3) ∧ ∀ I, P I → (3 : Cardinal.{u}) ≤ Cardinal.mk I := by
  constructor
  · obtain ⟨I,⟨e⟩,hi⟩ := positive
    exact ⟨I,hi,by
      simpa using Cardinal.mk_congr
        (e.symm.trans (Equiv.ulift.symm : Fin 3 ≃ ULift.{u} (Fin 3)))⟩
  · intro I hi
    exact GeneralJoint.cardinal_lower (reversal_capacity_iff.mp (obstruction I hi)).2

structure Assignment (I : Type u) where
  occupant : Role P invariant obstruction positive → I
  distinct : Function.Injective occupant
  compatible : P (Set.range occupant)

def fromInjection {I : Type u} (f : Role P invariant obstruction positive → I)
    (hf : Function.Injective f) : Assignment P invariant obstruction positive I :=
  ⟨f,hf,receives_three P invariant positive
    ⟨(coordinate P invariant obstruction positive).trans (Equiv.ofInjective f hf)⟩⟩

def LiveUnion (I : Type u) (x : I) : Prop :=
  ∃ a : Assignment P invariant obstruction positive I, ∃ r, a.occupant r = x

def Complete {I : Type u} (a : Assignment P invariant obstruction positive I) : Prop :=
  ∀ x, LiveUnion P invariant obstruction positive I x → ∃ r, a.occupant r = x

theorem full_live_union {I : Type u} (ht : ContainsTriple I) :
    ∀ x, LiveUnion P invariant obstruction positive I x := by
  intro x
  obtain ⟨f,hf⟩ := ht
  suffices h : ∃ (g : Fin 3 → I), Function.Injective g ∧ ∃ i, g i = x by
    obtain ⟨g,hg,i,hi⟩ := h
    exact ⟨fromInjection P invariant obstruction positive
      (g ∘ (coordinate P invariant obstruction positive).symm)
      (hg.comp (coordinate P invariant obstruction positive).symm.injective),
      coordinate P invariant obstruction positive i,
      by simpa only [fromInjection,Function.comp_apply,Equiv.symm_apply_apply] using hi⟩
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i,hi⟩ := hx
    exact ⟨f,hf,i,hi⟩
  · have h0 : x ≠ f 0 := fun he => hx ⟨0,he.symm⟩
    have h1 : x ≠ f 1 := fun he => hx ⟨1,he.symm⟩
    have h01 : f 0 ≠ f 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (hf he)
    exact ⟨tripleMap x (f 0) (f 1),tripleMap_injective ⟨h0,h1,h01⟩,0,rfl⟩

theorem no_assignment_below_capacity {I : Type u} (ht : ¬ContainsTriple I) :
    ¬Nonempty (Assignment P invariant obstruction positive I) := by
  rintro ⟨a⟩
  exact ht ⟨a.occupant ∘ coordinate P invariant obstruction positive,
    a.distinct.comp (coordinate P invariant obstruction positive).injective⟩

theorem complete_iff_three {I : Type u} (ht : ContainsTriple I) :
    (∃ a : Assignment P invariant obstruction positive I, Complete P invariant obstruction positive a) ↔
      ThreePositions I := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(coordinate P invariant obstruction positive).trans (Equiv.ofBijective a.occupant
      ⟨a.distinct,fun x => ha x (full_live_union P invariant obstruction positive ht x)⟩)⟩
  · rintro ⟨e⟩
    let f := (coordinate P invariant obstruction positive).symm.trans e
    exact ⟨fromInjection P invariant obstruction positive f f.injective,
      fun x _ => ⟨f.symm x,f.apply_symm_apply x⟩⟩

theorem homogeneous_orbit {I : Type u} (ht : ContainsTriple I)
    (a b : Assignment P invariant obstruction positive I)
    (ha : Complete P invariant obstruction positive a) (hb : Complete P invariant obstruction positive b) :
    ∃ τ : Equiv.Perm (Role P invariant obstruction positive), ∀ r, a.occupant (τ r) = b.occupant r := by
  let ea := Equiv.ofBijective a.occupant
    ⟨a.distinct,fun x => ha x (full_live_union P invariant obstruction positive ht x)⟩
  let eb := Equiv.ofBijective b.occupant
    ⟨b.distinct,fun x => hb x (full_live_union P invariant obstruction positive ht x)⟩
  exact ⟨eb.trans ea.symm,fun r => ea.apply_symm_apply (eb r)⟩

end
end PrimitiveStanding.GeneralCapacity
