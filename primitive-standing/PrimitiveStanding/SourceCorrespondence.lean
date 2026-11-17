import PrimitiveStanding.PrimitiveExports

/-! Record-retaining candidate semantics for the original witness problem,
Definitions 2.1,5.3,6.1. The declared receiving family is constructed and
checked in PhysicalReceipt. Other original models need not use this
family, be finite, or have any particular dynamics. Their actual records
and admission test remain arbitrary parameters. The theorem holds even
if that test grants every additional model; it therefore does not need
an exhaustive classification of all possible physical realizations.

This removes the finite-receipt restriction from the final certificate.
The envelope is proved extensionally equal to this record semantics.
That equivalence is internal, not an identification with an independently
formalized external P0 predicate. The interpretation is audited separately
in SOURCE_AUDIT.md, including the explicitly imported licensing boundary.
The finite receiver's source-question correspondence is documented in
SOURCE_CORRESPONDENCE.md; external formation licenses remain explicit.
-/
namespace PrimitiveStanding.SourceCorrespondence
open JointArchitecture ClosedOccupation
noncomputable section
universe u v w
variable (K : InheritedLicensing.Interface.{v})

structure OtherModels where
  Source : (I : Type u) → Type w
  incidence : ∀ {I}, Source I → DirectComparison I
  comparison : ∀ {I}, Source I → PhaseQuotient I Phase
  admitted : ∀ {I}, Source I → Prop

def additional (M : OtherModels.{u,w}) : Additional.{u} :=
  fun I q => ∃ s : M.Source I, M.admitted s ∧ (M.incidence s).Complete ∧ M.comparison s = q

inductive Record (M : OtherModels.{u,w}) (I : Type u) (q : PhaseQuotient I Phase) : Type (max u w) where
  | displayed (r : FiniteData K I q)
  | other (s : M.Source I) (admission : M.admitted s)
      (complete : (M.incidence s).Complete) (phase : M.comparison s = q)

def recordIncidence {M : OtherModels.{u,w}} {I : Type u} {q : PhaseQuotient I Phase} :
    Record K M I q → DirectComparison I
  | .displayed _ => completeComparison I
  | .other s _ _ _ => M.incidence s

theorem record_complete {M : OtherModels.{u,w}} {I : Type u} {q : PhaseQuotient I Phase}
    (r : Record K M I q) : (recordIncidence K r).Complete := by
  cases r with
  | displayed _ => exact completeComparison_complete I
  | other s hs hc hq => exact hc

def WitnessAdequate (M : OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) : Prop :=
  Live q ∧ Nonempty (Record K M I q)

theorem adequate_iff (M : OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) :
    Adequate K (additional M) q ↔ WitnessAdequate K M q := by
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    rcases h with h | h
    · obtain ⟨r⟩ := h
      exact ⟨Record.displayed r⟩
    · obtain ⟨s,hs,hc,hq⟩ := h
      exact ⟨Record.other s hs hc hq⟩
  · rintro ⟨hl,⟨r⟩⟩
    refine ⟨hl,?_⟩
    cases r with
    | displayed r => exact Or.inl ⟨r⟩
    | other s hs hc hq => exact Or.inr ⟨s,hs,hc,hq⟩

def Minimal (M : OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) : Prop :=
  WitnessAdequate K M q ∧ ∀ S : Set I, S ⊂ Set.univ →
    ¬WitnessAdequate K M (restrict (fun s : S => s.val) q)

theorem minimal_iff_envelope (M : OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) :
    Minimal K M q ↔ JointArchitecture.Minimal K (additional M) q := by
  simp only [Minimal,JointArchitecture.Minimal,JointArchitecture.AdequateOn,adequate_iff]

variable (licenses : InheritedLicensing.Received K)
include licenses

theorem minimal_iff_three (M : OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) :
    Minimal K M q ↔ Live q ∧ ThreePositions I := by
  rw [minimal_iff_envelope]
  exact JointArchitecture.minimal_iff K licenses (additional M) q

theorem template_is_original_minimal (M : OtherModels.{u,w}) :
    Minimal K M (template K licenses (additional M)).phase :=
  (minimal_iff_envelope K M _).mpr (template K licenses (additional M)).minimal

def CapacityAdequate (M : OtherModels.{u,w}) (I : Type u) : Prop :=
  ∃ q : PhaseQuotient I Phase, WitnessAdequate K M q

def Primitive (M : OtherModels.{u,w}) (I : Type u) : Prop :=
  CapacityAdequate K M I ∧ ∀ S : Set I, S ⊂ Set.univ → ¬CapacityAdequate K M S

theorem primitive_iff_three (M : OtherModels.{u,w}) (I : Type u) :
    Primitive K M I ↔ ThreePositions I := by
  simpa only [Primitive,CapacityAdequate,PrimitiveExports.Primitive,
    PrimitiveExports.CapacityAdequate,adequate_iff] using
      PrimitiveExports.primitive_iff_three K licenses (additional M) I

theorem nonpromotion (M : OtherModels.{u,w}) (I : Type u) (hI : ¬ThreePositions I) :
    ¬Primitive K M I := fun h => hI ((primitive_iff_three K licenses M I).mp h)

structure Construction (M : OtherModels.{u,w}) where
  Carrier : Type u
  phase : PhaseQuotient Carrier Phase
  minimal : Minimal K M phase
  physical : Record K M Carrier phase

def primitiveCount {M : OtherModels.{u,w}} (p : Construction K M) : ℕ := Nat.card p.Carrier

def positiveConstruction (M : OtherModels.{u,w}) : Construction K M :=
  let c := ClosedOccupation.positive K licenses (additional M)
  ⟨c.Carrier,c.phase,template_is_original_minimal K licenses M,.displayed c.physical⟩

theorem construction_count {M : OtherModels.{u,w}} (p : Construction K M) :
    primitiveCount K p = 3 :=
  three_positions_card ((minimal_iff_three K licenses M p.phase).mp p.minimal).2

theorem relational_count {M : OtherModels.{u,w}} {E : Type*}
    (Z : E → Construction K M → Prop) :
    ∃! h : ReaderDescent.Admitted Z → ℕ, ReaderDescent.Conserves Z (primitiveCount K) h := by
  apply ReaderDescent.exists_unique_descent
  intro e p p' _ _
  rw [construction_count K licenses p,construction_count K licenses p']

theorem descended_count {M : OtherModels.{u,w}} {E : Type*}
    (Z : E → Construction K M → Prop) (h : ReaderDescent.Admitted Z → ℕ)
    (hc : ReaderDescent.Conserves Z (primitiveCount K) h) (e : ReaderDescent.Admitted Z) : h e = 3 := by
  obtain ⟨p,hp⟩ := e.property
  exact (hc e p hp).trans (construction_count K licenses p)

theorem physical_occupants_three {M : OtherModels.{u,w}} {X : Type*}
    (p : Construction K M) (occupant : p.Carrier → X)
    (distinct : Function.Injective occupant) (complete : Function.Surjective occupant) :
    Nat.card X = 3 := by
  obtain ⟨e⟩ := ((minimal_iff_three K licenses M p.phase).mp p.minimal).2
  exact three_positions_card ⟨e.trans (Equiv.ofBijective occupant ⟨distinct,complete⟩)⟩

omit licenses in
theorem other_reader_exact {M : OtherModels.{u,w}} {E Y : Type*}
    (Z : E → Construction K M → Prop) (k : Construction K M → Y) :
    (∃ h : ReaderDescent.Admitted Z → Y, ReaderDescent.Conserves Z k h) ↔
      ReaderDescent.FibreConstant Z k := ReaderDescent.descent_iff_fibre_constant Z k

structure Certificate (M : OtherModels.{u,w}) (n : ℕ) where
  Carrier : Type u
  phase : PhaseQuotient Carrier Phase
  cardinal : Nat.card Carrier = n
  live : Live phase
  assignment : Assignment K licenses (additional M) phase
  complete : Complete K licenses (additional M) assignment
  physical : Record K M Carrier phase

def positive (M : OtherModels.{u,w}) : Certificate K licenses M 3 :=
  let c := ClosedOccupation.positive K licenses (additional M)
  ⟨c.Carrier,c.phase,c.cardinal,c.live,c.assignment,c.complete,.displayed c.physical⟩

def relabel {M : OtherModels.{u,w}} {n : ℕ} (c : Certificate K licenses M n)
    (τ : Equiv.Perm (Role K licenses (additional M))) : Certificate K licenses M n :=
  { c with assignment := ClosedOccupation.relabel K licenses (additional M) c.assignment τ
           complete := relabel_complete K licenses (additional M) c.live c.assignment c.complete τ }

theorem relabel_retains_record {M : OtherModels.{u,w}} {n : ℕ} (c : Certificate K licenses M n)
    (τ : Equiv.Perm (Role K licenses (additional M))) :
    (relabel K licenses c τ).physical = c.physical := rfl

/-- Necessity uses the independently derived template and its full live
union; it does not inspect the physical record or assume finite carriers. -/
theorem closed_iff (M : OtherModels.{u,w}) (n : ℕ) :
    Nonempty (Certificate K licenses M n) ↔ n = 3 := by
  constructor
  · rintro ⟨c⟩
    exact c.cardinal.symm.trans (three_positions_card
      (complete_three K licenses (additional M) c.live c.assignment c.complete))
  · rintro rfl
    exact ⟨positive K licenses M⟩

end
end PrimitiveStanding.SourceCorrespondence
