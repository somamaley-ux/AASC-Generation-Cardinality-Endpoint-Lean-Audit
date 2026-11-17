import PrimitiveStanding.GeneralJoint

/-! Theorem 3.9 at arbitrary additive coefficient group and fixed work
predicate. Source: DOI 22877229 pp.11–12, exact SHA dec4b1c…; Companion
contract general-template-source-contract.json and the read-only AASC
RoleOccupancy/RoleOccupancyAction interfaces consulted before construction.
Uniform reception is stated on every minimal live carrier, with no count
or template premise. The template is chosen from inhabited completions. -/
namespace PrimitiveStanding.GeneralTemplate
open GeneralJoint
noncomputable section
universe u v
variable {B : Type v} [AddCommGroup B]

structure Uniform (A : Target.{u} B) : Prop where
  nonvacuity : ∀ {I} (q : PhaseQuotient I B), A I q → Live q
  receives : ∀ {I} (q : PhaseQuotient I B), MinimalLive q → A I q

theorem reception (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A) :
    Reception A := by
  refine ⟨h.nonvacuity,?_,?_⟩
  · intro I q ha
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp (h.nonvacuity q ha)
    let f := tripleMap a b c
    have hf : Function.Injective f := tripleMap_injective (live_reader_distinct q ht)
    let e := Equiv.ofInjective f hf
    have hl : Live (restrict (fun s : Set.range f => s.val) q) := by
      apply (live_iff_triangle _).mpr
      exact ⟨e 0,e 1,e 2,by simpa [reader_restrict,e,f,tripleMap] using ht⟩
    have hm := three_minimal_live _ hl ⟨e⟩
    exact ⟨Set.range f,hm,h.receives _ hm⟩
  · have hc : ContainsTriple (ULift.{u} (Fin 3)) := ⟨ULift.up,ULift.up_injective⟩
    obtain ⟨q,hq⟩ := (reversal_capacity_iff (I := ULift.{u} (Fin 3))).mpr ⟨hB,hc⟩
    exact ⟨_,q,h.receives q (three_minimal_live q hq ⟨Equiv.ulift.symm⟩)⟩

theorem minimal_iff (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A)
    {I : Type u} (q : PhaseQuotient I B) :
    Minimal A q ↔ Live q ∧ ThreePositions I := by
  constructor
  · intro hm
    exact ⟨h.nonvacuity q hm.1,
      (minimal_iff_three A (reception A hB h) q hm.1).mp hm⟩
  · rintro ⟨hl,ht⟩
    have ha := h.receives q (three_minimal_live q hl ht)
    exact (minimal_iff_three A (reception A hB h) q ha).mpr ht

structure Completion (A : Target.{u} B) where
  Carrier : Type u
  phase : PhaseQuotient Carrier B
  minimal : Minimal A phase

theorem has_completion (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A) :
    Nonempty (Completion A) := by
  obtain ⟨I,q,ha,ht⟩ := attained_three A (reception A hB h)
  exact ⟨⟨I,q,(minimal_iff_three A (reception A hB h) q ha).mpr ht⟩⟩

def template (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A) : Completion A :=
  Classical.choice (has_completion A hB h)

abbrev Role (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A) :=
  (template A hB h).Carrier

theorem completion_three (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A)
    (c : Completion A) : ThreePositions c.Carrier := ((minimal_iff A hB h c.phase).mp c.minimal).2

theorem all_isomorphic (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A)
    (a b : Completion A) : Nonempty (a.Carrier ≃ b.Carrier) := by
  obtain ⟨ea⟩ := completion_three A hB h a
  obtain ⟨eb⟩ := completion_three A hB h b
  exact ⟨ea.symm.trans eb⟩

def coordinate (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A) :
    Fin 3 ≃ Role A hB h := Classical.choice (completion_three A hB h (template A hB h))

variable (A : Target.{u} B) (hB : ∃ z : B, z+z ≠ 0) (h : Uniform A)

structure Assignment {I : Type u} (q : PhaseQuotient I B) where
  occupant : Role A hB h → I
  injective : Function.Injective occupant
  compatible : Minimal A (restrict occupant q)

def LiveUnion {I : Type u} (q : PhaseQuotient I B) (x : I) : Prop :=
  ∃ a : Assignment A hB h q, ∃ r, a.occupant r = x

def Complete {I : Type u} {q : PhaseQuotient I B} (a : Assignment A hB h q) : Prop :=
  ∀ x, LiveUnion A hB h q x → ∃ r, a.occupant r = x

def fromComparison {I : Type u} {q : PhaseQuotient I B} (a : ComparisonAssignment q) :
    Assignment A hB h q where
  occupant r := a.occupant ((coordinate A hB h).symm r)
  injective := a.injective.comp (coordinate A hB h).symm.injective
  compatible := by
    apply (minimal_iff A hB h _).mpr
    refine ⟨?_,completion_three A hB h _⟩
    apply (live_iff_triangle _).mpr
    refine ⟨coordinate A hB h 0,coordinate A hB h 1,coordinate A hB h 2,?_⟩
    simpa only [reader_restrict,Equiv.symm_apply_apply] using a.live

theorem full_live_union {I : Type u} (q : PhaseQuotient I B) (hq : Live q) :
    ∀ x, LiveUnion A hB h q x := by
  intro x
  obtain ⟨a,r,hr⟩ := comparison_live_union_full q hq x
  exact ⟨fromComparison A hB h a,coordinate A hB h r,
    by simpa only [fromComparison,Equiv.symm_apply_apply] using hr⟩

theorem complete_surjective {I : Type u} {q : PhaseQuotient I B} (hq : Live q)
    (a : Assignment A hB h q) (hc : Complete A hB h a) : Function.Surjective a.occupant :=
  fun x => hc x (full_live_union A hB h q hq x)

theorem complete_iff_three {I : Type u} (q : PhaseQuotient I B) (hq : Live q) :
    (∃ a : Assignment A hB h q, Complete A hB h a) ↔ ThreePositions I := by
  constructor
  · rintro ⟨a,hc⟩
    exact ⟨(coordinate A hB h).trans
      (Equiv.ofBijective a.occupant ⟨a.injective,complete_surjective A hB h hq a hc⟩)⟩
  · rintro ⟨e⟩
    let f := (coordinate A hB h).symm.trans e
    let a : Assignment A hB h q := ⟨f,f.injective,
      (minimal_iff A hB h _).mpr ⟨(live_relabel f q).mpr hq,completion_three A hB h _⟩⟩
    exact ⟨a,fun x _ => ⟨f.symm x,f.apply_symm_apply x⟩⟩

def relabel {I : Type u} {q : PhaseQuotient I B} (a : Assignment A hB h q)
    (τ : Equiv.Perm (Role A hB h)) : Assignment A hB h q where
  occupant r := a.occupant (τ r)
  injective := a.injective.comp τ.injective
  compatible := by
    apply (minimal_iff A hB h _).mpr
    refine ⟨?_,completion_three A hB h _⟩
    have hl := (minimal_iff A hB h _).mp a.compatible
    have he : restrict (fun r => a.occupant (τ r)) q = restrict τ (restrict a.occupant q) := by
      apply triangleReader_injective
      funext i j k
      simp only [reader_restrict]
    rw [he]
    exact (live_relabel τ (restrict a.occupant q)).mpr hl.1

theorem homogeneous_orbit {I : Type u} {q : PhaseQuotient I B} (hq : Live q)
    (a b : Assignment A hB h q) (ha : Complete A hB h a) (hb : Complete A hB h b) :
    ∃ τ : Equiv.Perm (Role A hB h), (relabel A hB h a τ).occupant = b.occupant := by
  let ea := Equiv.ofBijective a.occupant ⟨a.injective,complete_surjective A hB h hq a ha⟩
  let eb := Equiv.ofBijective b.occupant ⟨b.injective,complete_surjective A hB h hq b hb⟩
  exact ⟨eb.trans ea.symm,funext (fun r => ea.apply_symm_apply (eb r))⟩

theorem reader_transport {I : Type u} {q : PhaseQuotient I B} {Y : Type*}
    (a : Assignment A hB h q) (τ : Equiv.Perm (Role A hB h)) (reader : I → Y) :
    reader ∘ (relabel A hB h a τ).occupant = (reader ∘ a.occupant) ∘ τ := rfl

end
end PrimitiveStanding.GeneralTemplate
