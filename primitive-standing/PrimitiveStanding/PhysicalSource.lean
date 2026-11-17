import PrimitiveStanding.SourceCone
import PrimitiveStanding.HiggsBridge
import PrimitiveStanding.BoundaryInstrument
import PrimitiveStanding.ReceiverInventory

/-! One physical source and its required overlap maps. Source: Def.2.1,
Section 4, PCR-5 Def.11.1/Thm.11.2 and Section 18. The cone is built from
actual matrices and partial interpretations. No provenance or count label
is an edge of this diagram. The law-only parent adds a law object, not a
right-handed neutral-fermion carrier. -/
namespace PrimitiveStanding.PhysicalSource
open Matrix TypedReceiver TensorWires GeneratedUses SourceCone
noncomputable section
universe u

structure Point (I : Type u) where
  edges : Cochain I Phase
  v : ℝ
  mu : ℝ
  ell : ℝ
  gaugeCoupling : Fin 3 → ℝ

def Admitted {I : Type u} (p : Point I) : Prop :=
  0 < p.v ∧ 0 < p.mu ∧ 0 < p.ell ∧ ∀ a, 0 < p.gaugeCoupling a

def point {I : Type u} (c : Cochain I Phase) : Point I := ⟨c,1,1,1,fun _ => 1⟩

theorem point_admitted {I : Type u} (c : Cochain I Phase) : Admitted (point c) := by
  norm_num [Admitted,point]

inductive ParentNode where
  | matter (s : Sector)
  | gauge (a : Fin 3)
  | higgs
  | weinbergLaw
  deriving DecidableEq, Fintype

variable {I : Type u} [Fintype I] [DecidableEq I]
abbrev L := Copy Sector.leptonLeft I
abbrev M := Matrix (L (I := I)) (L (I := I)) ℂ
abbrev Gen := ReceiverInventory.Generator I
abbrev Spaces := ReceiverInventory.Space I

def inventory (p : Point I) : Interpretation (Spaces (I := I)) (Gen (I := I)) :=
  fun {a b} => ReceiverInventory.interpret p.edges p.v p.mu (a := a) (b := b)

inductive View where
  | higgs | charged | eft | mass | response | gram | flow | boundary | fixation
  | protocol (L E : ℝ)
  | chargedAttachments | weinbergAttachment
  | generators | failures | histories
  deriving DecidableEq

abbrev Charged :=
  Option (Matrix (Copy Sector.quarkLeft I) (Copy Sector.upRight I) ℂ) ×
  Option (Matrix (Copy Sector.quarkLeft I) (Copy Sector.downRight I) ℂ) ×
  Option (Matrix (Copy Sector.leptonLeft I) (Copy Sector.chargedRight I) ℂ)

abbrev FailureRecord := ∀ a b, Use (Gen (I := I)) a b → Bool
abbrev HistoryRecord := ∀ a b, Use (Gen (I := I)) a b →
  Event (Spaces (I := I)) (Gen (I := I))

abbrev ChargedAttachments :=
  Option (Matrix (ULift.{u} (Fin 1))
    (CarrierIndex I .quarkLeft × (ULift.{u} (Fin 2) × CarrierIndex I .upRight)) ℂ) ×
  Option (Matrix (ULift.{u} (Fin 1))
    (CarrierIndex I .quarkLeft × (ULift.{u} (Fin 2) × CarrierIndex I .downRight)) ℂ) ×
  Option (Matrix (ULift.{u} (Fin 1))
    (CarrierIndex I .leptonLeft × (ULift.{u} (Fin 2) × CarrierIndex I .chargedRight)) ℂ)

abbrev WeinbergAttachment := Option (Matrix (ULift.{u} (Fin 1))
  ((ULift.{u} (Fin 2) × CarrierIndex I .leptonLeft) ×
    (ULift.{u} (Fin 2) × CarrierIndex I .leptonLeft)) ℂ)

def Object : View → Type u
  | .higgs => ULift.{u} (ℝ × ℝ)
  | .charged => Charged (I := I)
  | .chargedAttachments => ChargedAttachments (I := I)
  | .weinbergAttachment => WeinbergAttachment (I := I)
  | .eft => ℝ × Option (M (I := I))
  | .mass | .gram => Option (M (I := I))
  | .response => ℝ × M (I := I)
  | .flow => ℝ × (ℝ → M (I := I))
  | .protocol _ _ => Option (M (I := I))
  | .boundary => ℝ → L (I := I) → L (I := I) → ℂ
  | .fixation => ULift.{u} ℝ
  | .generators => ℝ × Interpretation (Spaces (I := I)) (Gen (I := I))
  | .failures => FailureRecord (I := I)
  | .histories => HistoryRecord (I := I)

inductive Arrow : View → View → Type where
  | higgs_fixation : Arrow .higgs .fixation
  | eft_fixation : Arrow .eft .fixation
  | generators_eft : Arrow .generators .eft
  | generators_charged : Arrow .generators .charged
  | charged_attachments : Arrow .charged .chargedAttachments
  | generators_attachments : Arrow .generators .chargedAttachments
  | eft_attachment : Arrow .eft .weinbergAttachment
  | generators_weinberg : Arrow .generators .weinbergAttachment
  | eft_mass : Arrow .eft .mass
  | mass_gram : Arrow .mass .gram
  | response_gram : Arrow .response .gram
  | response_flow : Arrow .response .flow
  | flow_boundary : Arrow .flow .boundary
  | flow_protocol (L E : ℝ) : Arrow .flow (.protocol L E)
  | generators_protocol (L E : ℝ) : Arrow .generators (.protocol L E)
  | generators_failures : Arrow .generators .failures
  | generators_histories : Arrow .generators .histories

def map : ∀ {a b}, Arrow a b → Object (I := I) a → Object (I := I) b
  | _,_,.higgs_fixation,x => ⟨x.down.1⟩
  | _,_,.eft_fixation,x => ⟨x.1⟩
  | _,_,.generators_eft,x => (x.1,x.2 ReceiverInventory.Generator.neutral)
  | _,_,.generators_charged,x => (x.2 .up,x.2 .down,x.2 .charged)
  | _,_,.charged_attachments,x =>
      (x.1.map FullAttachments.up,x.2.1.map FullAttachments.down,x.2.2.map FullAttachments.charged)
  | _,_,.generators_attachments,x =>
      (x.2 .upAttachment,x.2 .downAttachment,x.2 .chargedAttachment)
  | _,_,.eft_attachment,x => x.2.map FullAttachments.weinberg
  | _,_,.generators_weinberg,x => x.2 .weinbergAttachment
  | _,_,.eft_mass,x => x.2.map (fun K => (((x.1^2/2 : ℝ) : ℂ) • K))
  | _,_,.mass_gram,x => x.map (fun m => m.conjTranspose*m)
  | _,_,.response_gram,x => some ((x.1^2 : ℂ) • x.2)
  | _,_,.response_flow,x => (x.1,fun t => NormedSpace.exp ((-Complex.I*t) • x.2))
  | _,_,.flow_boundary,U => fun t i j => Matrix.trace
      (UniformResponse.occurrence j * U.2 t * UniformResponse.occurrence i * (U.2 t).conjTranspose)
  | _,_,.flow_protocol L E,U => if 0 < E ∧ 0 < U.1 then
      some (U.2 (CoherentBoundary.propagationTime U.1 L E)) else none
  | _,_,.generators_protocol L E,x => x.2 (.propagation L E)
  | _,_,.generators_failures,x => fun _ _ e => (eval _ x.2 e).isNone
  | _,_,.generators_histories,x => fun _ _ e => record _ x.2 e

def diagram : SourceCone.Diagram View where
  Object := Object (I := I)
  Arrow := Arrow
  map := map

def values (p : Point I) : (diagram (I := I)).Values
  | .higgs => ⟨(p.v,p.ell)⟩
  | .charged => (some SharedMatrixPacket.Yu,
      some (TypedReceiver.downYukawa p.edges UniformResponse.chosenDiagonal),some SharedMatrixPacket.Ye)
  | .chargedAttachments => (some (FullAttachments.up SharedMatrixPacket.Yu),
      some (FullAttachments.down (TypedReceiver.downYukawa p.edges UniformResponse.chosenDiagonal)),
      some (FullAttachments.charged SharedMatrixPacket.Ye))
  | .weinbergAttachment => some (FullAttachments.weinberg (NeutralResponse.coefficient p.mu p.v))
  | .eft => (p.v,some (NeutralResponse.coefficient p.mu p.v))
  | .mass => some (NeutralResponse.mass p.mu)
  | .response => (p.mu,NeutralResponse.response)
  | .gram => some ((p.mu^2 : ℂ) • NeutralResponse.response)
  | .flow => (p.mu,fun t => CoherentBoundary.evolution (I := L (I := I)) t)
  | .protocol ℓ E => if 0 < E ∧ 0 < p.mu then
      some (CoherentBoundary.evolution (I := L (I := I))
        (CoherentBoundary.propagationTime p.mu ℓ E)) else none
  | .boundary => CoherentBoundary.readout
  | .fixation => ⟨p.v⟩
  | .generators => (p.v,inventory p)
  | .failures => fun _ _ e => (eval _ (inventory p) e).isNone
  | .histories => fun _ _ e => record _ (inventory p) e

/-- Every overlap is evaluated at this same p. In particular the EFT mass,
mass-squared response, unitary kernel and boundary reader cannot be chosen
independently. Failures are projections of this same partial evaluation. -/
theorem compatible (p : Point I) (hp : Admitted p) :
    (diagram (I := I)).Compatible (values p) := by
  intro a b e
  cases e with
  | higgs_fixation => rfl
  | eft_fixation => rfl
  | generators_eft =>
    change (p.v,inventory p ReceiverInventory.Generator.neutral) = _
    unfold inventory ReceiverInventory.interpret
    rw [if_pos (show 0 < p.v ∧ 0 < p.mu from ⟨hp.1,hp.2.1⟩)]
    rfl
  | generators_charged => rfl
  | charged_attachments => rfl
  | generators_attachments => rfl
  | eft_attachment => rfl
  | generators_weinberg =>
    change (if 0 < p.v ∧ 0 < p.mu then
      some (FullAttachments.weinberg (NeutralResponse.coefficient (I := L (I := I)) p.mu p.v))
      else none) = some (FullAttachments.weinberg (NeutralResponse.coefficient p.mu p.v))
    exact if_pos ⟨hp.1,hp.2.1⟩
  | eft_mass =>
    change some ((((p.v^2/2 : ℝ) : ℂ) • NeutralResponse.coefficient (I := L (I := I)) p.mu p.v)) = _
    rw [NeutralResponse.common_higgs_fixation p.mu p.v hp.1]
    rfl
  | mass_gram =>
    change some ((NeutralResponse.mass (I := L (I := I)) p.mu).conjTranspose * NeutralResponse.mass p.mu) = _
    rw [NeutralResponse.mass_response]
    rfl
  | response_gram => rfl
  | response_flow =>
    change (p.mu,fun t : ℝ => NormedSpace.exp ((-Complex.I*(t : ℂ)) •
      NeutralResponse.response (I := L (I := I)))) =
      (p.mu,fun t : ℝ => (CoherentBoundary.evolution (I := L (I := I)) t :
        Matrix (L (I := I)) (L (I := I)) ℂ))
    apply Prod.ext
    · rfl
    · funext t
      exact (CoherentBoundary.evolution_eq_exp t).symm
  | flow_boundary => rfl
  | flow_protocol _ _ => rfl
  | generators_protocol _ _ => rfl
  | generators_failures => rfl
  | generators_histories => rfl

def sourceCone : (diagram (I := I)).Cone {p : Point I // Admitted p} where
  projection a p := values p.val a
  commute e p := compatible p.val p.property e

def realize (p : Point I) (hp : Admitted p) : (diagram (I := I)).Realization (values p) where
  Source := {p : Point I // Admitted p}
  point := ⟨p,hp⟩
  cone := sourceCone
  recover _ := rfl

theorem every_phase_source [Nonempty I] (q : PhaseQuotient I Phase) :
    ∃ p : Point I, phaseClass p.edges = q ∧ Admitted p ∧
      Nonempty ((diagram (I := I)).Realization (values p)) := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := Phase)).range q
  exact ⟨point c,hc,point_admitted c,⟨realize (point c) (point_admitted c)⟩⟩

end
end PrimitiveStanding.PhysicalSource
