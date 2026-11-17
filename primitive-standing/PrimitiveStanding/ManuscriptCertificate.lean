import PrimitiveStanding.SourceCorrespondence

/-! Definition 5.3's four clauses, independently presented using an
arbitrary minimal whole target completion, IMAGE supports and existential
joint receipts, literal live-union coverage, and a homogeneous orbit.
The interpretation below proves equivalence to the encoded certificate;
it does not assume count three or equivalence to an unknown external
certificate. It preserves the whole physical record. The external
formation licenses and OtherModels' physical meaning remain explicit.
Companion manuscript-certificate-source-contract.json, Defs.2.1/3.4/5.3,
and read-only AASC RoleOccupancy were consulted before construction. -/
namespace PrimitiveStanding.ManuscriptCertificate
open JointArchitecture
noncomputable section
universe u v w
variable (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
variable (M : SourceCorrespondence.OtherModels.{u,w})
abbrev Extra := SourceCorrespondence.additional M
variable (T : Completion K (Extra M))

def targetEquiv : Role K licenses (Extra M) ≃ T.Carrier :=
  Classical.choice (all_completions_isomorphic K licenses (Extra M) (template K licenses (Extra M)) T)

theorem live_image_iff {R I : Type u} (f : R → I) (hf : Function.Injective f)
    (q : PhaseQuotient I Phase) :
    Live (restrict (fun s : Set.range f => s.val) q) ↔ Live (restrict f q) := by
  let e := Equiv.ofInjective f hf
  have he : restrict e (restrict (fun s : Set.range f => s.val) q) = restrict f q := by
    apply triangleReader_injective
    funext i j k
    simp only [reader_restrict]
    rfl
  rw [←he]
  exact (live_relabel e _).symm

structure Preassignment {I : Type u} (q : PhaseQuotient I Phase) where
  occupant : T.Carrier → I
  distinct : Function.Injective occupant
  support : SourceCorrespondence.Minimal K M (restrict (fun s : Set.range occupant => s.val) q)
  joint : Nonempty (SourceCorrespondence.Record K M (Set.range occupant)
    (restrict (fun s : Set.range occupant => s.val) q))

def LiveUnion {I : Type u} (q : PhaseQuotient I Phase) (x : I) : Prop :=
  ∃ a : Preassignment K M T q, ∃ r, a.occupant r = x

def Complete {I : Type u} {q : PhaseQuotient I Phase} (a : Preassignment K M T q) : Prop :=
  Set.range a.occupant = {x | LiveUnion K M T q x}

def toAssignment {I : Type u} {q : PhaseQuotient I Phase} (a : Preassignment K M T q) :
    ClosedOccupation.Assignment K licenses (Extra M) q where
  occupant r := a.occupant (targetEquiv K licenses M T r)
  injective := a.distinct.comp (targetEquiv K licenses M T).injective
  compatible := by
    apply (JointArchitecture.minimal_iff K licenses (Extra M) _).mpr
    refine ⟨?_,template_three K licenses (Extra M)⟩
    have hl := ((live_image_iff a.occupant a.distinct q).mp a.support.1.1)
    have he : restrict (fun r => a.occupant (targetEquiv K licenses M T r)) q =
        restrict (targetEquiv K licenses M T) (restrict a.occupant q) := by
      apply triangleReader_injective
      funext i j k
      simp only [reader_restrict]
    rw [he]
    exact (live_relabel (targetEquiv K licenses M T) _).mpr hl

def fromAssignment {I : Type u} {q : PhaseQuotient I Phase}
    (a : ClosedOccupation.Assignment K licenses (Extra M) q) : Preassignment K M T q := by
  classical
  let f := a.occupant ∘ (targetEquiv K licenses M T).symm
  have hf : Function.Injective f := a.injective.comp (targetEquiv K licenses M T).symm.injective
  have hl : Live (restrict f q) := by
    have h := (live_relabel (targetEquiv K licenses M T).symm (restrict a.occupant q)).mpr
      a.compatible.1.1
    have he : restrict (targetEquiv K licenses M T).symm (restrict a.occupant q) = restrict f q := by
      apply triangleReader_injective
      funext i j k
      simp only [reader_restrict]
      rfl
    exact he ▸ h
  have hli := (live_image_iff f hf q).mpr hl
  have ht : ThreePositions (Set.range f) := by
    obtain ⟨e⟩ := completion_three K licenses (Extra M) T
    exact ⟨e.trans (Equiv.ofInjective f hf)⟩
  have hm := (SourceCorrespondence.minimal_iff_three K licenses M _).mpr ⟨hli,ht⟩
  let e := Classical.choice ht
  letI : Fintype (Set.range f) := Fintype.ofEquiv (Fin 3) e
  letI : Nonempty (Set.range f) := ⟨e 0⟩
  exact ⟨f,hf,hm,⟨.displayed (JointArchitecture.construct K licenses _)⟩⟩

include licenses in
theorem full_live_union {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q) :
    ∀ x, LiveUnion K M T q x := by
  intro x
  obtain ⟨a,r,hr⟩ := ClosedOccupation.full_live_union K licenses (Extra M) q hq x
  exact ⟨fromAssignment K licenses M T a,targetEquiv K licenses M T r,
    by simpa only [fromAssignment,Function.comp_apply,Equiv.symm_apply_apply] using hr⟩

include licenses in
theorem complete_surjective {I : Type u} {q : PhaseQuotient I Phase} (hq : Live q)
    (a : Preassignment K M T q) (hc : Complete K M T a) : Function.Surjective a.occupant := by
  intro x
  have hx : x ∈ Set.range a.occupant := by
    rw [hc]
    exact full_live_union K licenses M T q hq x
  exact hx

def HomogeneousOrbit {I : Type u} (q : PhaseQuotient I Phase) : Prop :=
  ∀ a b : Preassignment K M T q, Complete K M T a → Complete K M T b →
    ∃ τ : Equiv.Perm T.Carrier, ∀ r, a.occupant (τ r) = b.occupant r

include licenses in
theorem homogeneous_orbit {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q) :
    HomogeneousOrbit K M T q := by
  intro a b ha hb
  let ea := Equiv.ofBijective a.occupant ⟨a.distinct,complete_surjective K licenses M T hq a ha⟩
  let eb := Equiv.ofBijective b.occupant ⟨b.distinct,complete_surjective K licenses M T hq b hb⟩
  exact ⟨eb.trans ea.symm,fun r => ea.apply_symm_apply (eb r)⟩

/-- Literal candidate, preassignment/full-union, joint-receipt and orbit
clauses. T is a separately supplied minimal whole target completion. -/
structure Closed (n : ℕ) where
  Carrier : Type u
  phase : PhaseQuotient Carrier Phase
  cardinal : Nat.card Carrier = n
  holonomy : Live phase
  preassignment : Preassignment K M T phase
  coverage : Complete K M T preassignment
  physical : SourceCorrespondence.Record K M Carrier phase
  lawfulOrbit : HomogeneousOrbit K M T phase

def interpret {n : ℕ} (c : Closed K M T n) : SourceCorrespondence.Certificate K licenses M n where
  Carrier := c.Carrier
  phase := c.phase
  cardinal := c.cardinal
  live := c.holonomy
  assignment := toAssignment K licenses M T c.preassignment
  complete := by
    intro x _
    obtain ⟨r,hr⟩ := complete_surjective K licenses M T c.holonomy c.preassignment c.coverage x
    exact ⟨(targetEquiv K licenses M T).symm r,by
      simpa only [toAssignment,Equiv.apply_symm_apply] using hr⟩
  physical := c.physical

def receive {n : ℕ} (c : SourceCorrespondence.Certificate K licenses M n) : Closed K M T n where
  Carrier := c.Carrier
  phase := c.phase
  cardinal := c.cardinal
  holonomy := c.live
  preassignment := fromAssignment K licenses M T c.assignment
  coverage := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨fromAssignment K licenses M T c.assignment,r,hr⟩
    · intro _
      obtain ⟨r,hr⟩ := ClosedOccupation.complete_surjective K licenses (Extra M)
        c.live c.assignment c.complete x
      exact ⟨targetEquiv K licenses M T r,by
        simpa only [fromAssignment,Function.comp_apply,Equiv.symm_apply_apply] using hr⟩
  physical := c.physical
  lawfulOrbit := homogeneous_orbit K licenses M T c.phase c.live

theorem interpret_retains_record {n : ℕ} (c : Closed K M T n) :
    (interpret K licenses M T c).physical = c.physical := rfl

theorem receive_retains_record {n : ℕ} (c : SourceCorrespondence.Certificate K licenses M n) :
    (receive K licenses M T c).physical = c.physical := rfl

theorem assignment_roundtrip {I : Type u} {q : PhaseQuotient I Phase}
    (a : ClosedOccupation.Assignment K licenses (Extra M) q) :
    toAssignment K licenses M T (fromAssignment K licenses M T a) = a := by
  cases a
  simp only [toAssignment,fromAssignment,Function.comp_apply,Equiv.symm_apply_apply]

theorem preassignment_roundtrip {I : Type u} {q : PhaseQuotient I Phase}
    (a : Preassignment K M T q) :
    fromAssignment K licenses M T (toAssignment K licenses M T a) = a := by
  cases a
  simp only [toAssignment,fromAssignment,Function.comp_def,Equiv.apply_symm_apply]

theorem interpret_receive {n : ℕ} (c : SourceCorrespondence.Certificate K licenses M n) :
    interpret K licenses M T (receive K licenses M T c) = c := by
  cases c
  simp only [interpret,receive,assignment_roundtrip]

theorem receive_interpret {n : ℕ} (c : Closed K M T n) :
    receive K licenses M T (interpret K licenses M T c) = c := by
  cases c
  simp only [receive,interpret,preassignment_roundtrip]

def certificateEquiv (n : ℕ) : Closed K M T n ≃ SourceCorrespondence.Certificate K licenses M n where
  toFun := interpret K licenses M T
  invFun := receive K licenses M T
  left_inv := receive_interpret K licenses M T
  right_inv := interpret_receive K licenses M T

/- Cor.6.3's three-way equivalence, retaining the specified joint receipt. -/
include licenses in
theorem standing_occupation {I : Type u} (q : PhaseQuotient I Phase) (hq : Live q)
    (physical : SourceCorrespondence.Record K M I q) :
    (SourceCorrespondence.Minimal K M q ↔ ThreePositions I) ∧
      (ThreePositions I ↔ ∃ a : Preassignment K M T q, Complete K M T a) := by
  refine ⟨?_,?_⟩
  · simpa only [hq,true_and] using SourceCorrespondence.minimal_iff_three K licenses M q
  · constructor
    · intro ht
      let c : SourceCorrespondence.Certificate K licenses M 3 :=
        ⟨I,q,three_positions_card ht,hq,ClosedOccupation.atThree K licenses (Extra M) q hq ht,
          ClosedOccupation.atThree_complete K licenses (Extra M) q hq ht,physical⟩
      exact ⟨(receive K licenses M T c).preassignment,(receive K licenses M T c).coverage⟩
    · rintro ⟨a,ha⟩
      obtain ⟨e⟩ := completion_three K licenses (Extra M) T
      exact ⟨e.trans (Equiv.ofBijective a.occupant
        ⟨a.distinct,complete_surjective K licenses M T hq a ha⟩)⟩

theorem exists_iff_encoded (n : ℕ) :
    Nonempty (Closed K M T n) ↔ Nonempty (SourceCorrespondence.Certificate K licenses M n) :=
  ⟨fun ⟨c⟩ => ⟨interpret K licenses M T c⟩,fun ⟨c⟩ => ⟨receive K licenses M T c⟩⟩

include licenses in
theorem closed_iff (n : ℕ) : Nonempty (Closed K M T n) ↔ n = 3 :=
  (exists_iff_encoded K licenses M T n).trans (SourceCorrespondence.closed_iff K licenses M n)

end
end PrimitiveStanding.ManuscriptCertificate
