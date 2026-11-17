import PrimitiveStanding.JointArchitecture

/-! Actual occupation of the independently derived joint template,
Definitions 5.3 / Theorem 5.4. All candidate sets, including infinite ones,
are allowed. The certificate retains the physical receipt data. The proof
of necessity uses template minimality and full live-union coverage, before
inspecting any finiteness data carried by the physical receipt. -/
namespace PrimitiveStanding.ClosedOccupation
open JointArchitecture
noncomputable section
universe u v
variable (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
variable (extra : Additional.{u})
abbrev R := Role K licenses extra

structure Assignment {I : Type u} (q : PhaseQuotient I Phase) where
  occupant : R K licenses extra → I
  injective : Function.Injective occupant
  compatible : Minimal K extra (restrict occupant q)

def LiveUnion {I : Type u} (q : PhaseQuotient I Phase) (x : I) : Prop :=
  ∃ a : Assignment K licenses extra q, ∃ r, a.occupant r = x

def Complete {I : Type u} {q : PhaseQuotient I Phase} (a : Assignment K licenses extra q) : Prop :=
  ∀ x, LiveUnion K licenses extra q x → ∃ r, a.occupant r = x

def fromComparison {I : Type u} {q : PhaseQuotient I Phase} (a : ComparisonAssignment q) :
    Assignment K licenses extra q where
  occupant r := a.occupant ((roleCoordinate K licenses extra).symm r)
  injective := a.injective.comp (roleCoordinate K licenses extra).symm.injective
  compatible := by
    apply (minimal_iff K licenses extra _).mpr
    refine ⟨?_,template_three K licenses extra⟩
    apply (live_iff_triangle _).mpr
    refine ⟨roleCoordinate K licenses extra 0,roleCoordinate K licenses extra 1,
      roleCoordinate K licenses extra 2,?_⟩
    simpa only [reader_restrict,Equiv.symm_apply_apply] using a.live

theorem full_live_union {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q) :
    ∀ x, LiveUnion K licenses extra q x := by
  intro x
  obtain ⟨a,r,hr⟩ := comparison_live_union_full q hq x
  exact ⟨fromComparison K licenses extra a,roleCoordinate K licenses extra r,
    by simpa only [fromComparison,Equiv.symm_apply_apply] using hr⟩

theorem image_minimal {I : Type u} {q : PhaseQuotient I Phase}
    (a : Assignment K licenses extra q) :
    Minimal K extra (restrict (fun x : Set.range a.occupant => x.val) q) := by
  apply (minimal_iff K licenses extra _).mpr
  constructor
  · obtain ⟨i,j,k,ht⟩ := (live_iff_triangle _).mp a.compatible.1.1
    apply (live_iff_triangle _).mpr
    refine ⟨⟨a.occupant i,⟨i,rfl⟩⟩,⟨a.occupant j,⟨j,rfl⟩⟩,
      ⟨a.occupant k,⟨k,rfl⟩⟩,?_⟩
    simpa only [reader_restrict] using ht
  · exact ⟨(roleCoordinate K licenses extra).trans (Equiv.ofInjective a.occupant a.injective)⟩

def image_receipt {I : Type u} {q : PhaseQuotient I Phase}
    (a : Assignment K licenses extra q) :
    FiniteData K (Set.range a.occupant) (restrict (fun x : Set.range a.occupant => x.val) q) := by
  classical
  let e := (roleCoordinate K licenses extra).trans (Equiv.ofInjective a.occupant a.injective)
  letI : Fintype (Set.range a.occupant) := Fintype.ofEquiv (Fin 3) e
  letI : Nonempty (Set.range a.occupant) := ⟨e 0⟩
  exact construct K licenses _

theorem complete_surjective {I : Type u} {q : PhaseQuotient I Phase} (hq : Live q)
    (a : Assignment K licenses extra q) (hc : Complete K licenses extra a) :
    Function.Surjective a.occupant := fun x => hc x (full_live_union K licenses extra q hq x)

theorem complete_three {I : Type u} {q : PhaseQuotient I Phase} (hq : Live q)
    (a : Assignment K licenses extra q) (hc : Complete K licenses extra a) : ThreePositions I :=
  ⟨(roleCoordinate K licenses extra).trans
    (Equiv.ofBijective a.occupant ⟨a.injective,complete_surjective K licenses extra hq a hc⟩)⟩

theorem live_equiv {A B : Type u} (e : A ≃ B) (q : PhaseQuotient B Phase) :
    Live (restrict e q) ↔ Live q := by
  constructor
  · intro h
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp h
    exact (live_iff_triangle _).mpr ⟨e a,e b,e c,by simpa only [reader_restrict] using ht⟩
  · intro h
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp h
    exact (live_iff_triangle _).mpr ⟨e.symm a,e.symm b,e.symm c,
      by simpa only [reader_restrict,Equiv.apply_symm_apply] using ht⟩

def atThree {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q) (h3 : ThreePositions I) :
    Assignment K licenses extra q := by
  let e := (roleCoordinate K licenses extra).symm.trans (Classical.choice h3)
  refine ⟨e,e.injective,(minimal_iff K licenses extra _).mpr
    ⟨(live_equiv e q).mpr hq,template_three K licenses extra⟩⟩

theorem atThree_complete {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q)
    (h3 : ThreePositions I) : Complete K licenses extra (atThree K licenses extra q hq h3) := by
  intro x _
  let e := (roleCoordinate K licenses extra).symm.trans (Classical.choice h3)
  exact ⟨e.symm x,e.apply_symm_apply x⟩

def relabel {I : Type u} {q : PhaseQuotient I Phase} (a : Assignment K licenses extra q)
    (τ : Equiv.Perm (R K licenses extra)) : Assignment K licenses extra q where
  occupant r := a.occupant (τ r)
  injective := a.injective.comp τ.injective
  compatible := by
    apply (minimal_iff K licenses extra _).mpr
    refine ⟨?_,template_three K licenses extra⟩
    obtain ⟨i,j,k,ht⟩ := (live_iff_triangle _).mp a.compatible.1.1
    apply (live_iff_triangle _).mpr
    refine ⟨τ.symm i,τ.symm j,τ.symm k,?_⟩
    simpa only [reader_restrict,Equiv.apply_symm_apply] using ht

theorem relabel_complete {I : Type u} {q : PhaseQuotient I Phase} (hq : Live q)
    (a : Assignment K licenses extra q) (hc : Complete K licenses extra a)
    (τ : Equiv.Perm (R K licenses extra)) :
    Complete K licenses extra (relabel K licenses extra a τ) := by
  intro x _
  obtain ⟨r,hr⟩ := complete_surjective K licenses extra hq a hc x
  exact ⟨τ.symm r,by simpa only [relabel,Equiv.apply_symm_apply] using hr⟩

theorem homogeneous_orbit {I : Type u} {q : PhaseQuotient I Phase} (hq : Live q)
    (a b : Assignment K licenses extra q) (ha : Complete K licenses extra a)
    (hb : Complete K licenses extra b) :
    ∃ τ : Equiv.Perm (R K licenses extra),
      (relabel K licenses extra a τ).occupant = b.occupant := by
  let ea := Equiv.ofBijective a.occupant ⟨a.injective,complete_surjective K licenses extra hq a ha⟩
  let eb := Equiv.ofBijective b.occupant ⟨b.injective,complete_surjective K licenses extra hq b hb⟩
  refine ⟨eb.trans ea.symm,?_⟩
  funext r
  exact ea.apply_symm_apply (eb r)

/-- Role transport changes the role-indexed questions, while the physical
packet and its full interpreted records remain fixed. It is not a
stabilizer assertion about numerically decorated mass matrices. -/
theorem role_reader_transport {I : Type u} {q : PhaseQuotient I Phase} {Y : Type*}
    (a : Assignment K licenses extra q) (τ : Equiv.Perm (R K licenses extra)) (reader : I → Y) :
    reader ∘ (relabel K licenses extra a τ).occupant = (reader ∘ a.occupant) ∘ τ := rfl

structure Certificate (n : ℕ) where
  Carrier : Type u
  phase : PhaseQuotient Carrier Phase
  cardinal : Nat.card Carrier = n
  live : Live phase
  assignment : Assignment K licenses extra phase
  complete : Complete K licenses extra assignment
  physical : FiniteData K Carrier phase

def positive : Certificate K licenses extra 3 := by
  classical
  let c := template K licenses extra
  have hq := c.minimal.1.1
  have h3 := template_three K licenses extra
  letI : Fintype (R K licenses extra) := Fintype.ofEquiv (Fin 3) (roleCoordinate K licenses extra)
  letI : Nonempty (R K licenses extra) := ⟨roleCoordinate K licenses extra 0⟩
  exact ⟨R K licenses extra,c.phase,template_card K licenses extra,hq,
    atThree K licenses extra c.phase hq h3,atThree_complete K licenses extra c.phase hq h3,
    construct K licenses c.phase⟩

theorem closed_iff (n : ℕ) : Nonempty (Certificate K licenses extra n) ↔ n = 3 := by
  constructor
  · rintro ⟨c⟩
    have h3 := complete_three K licenses extra c.live c.assignment c.complete
    exact c.cardinal.symm.trans (three_positions_card h3)
  · rintro rfl
    exact ⟨positive K licenses extra⟩

end
end PrimitiveStanding.ClosedOccupation
