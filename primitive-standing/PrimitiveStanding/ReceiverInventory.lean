import PrimitiveStanding.GaugeReceiver
import PrimitiveStanding.FullAttachments

/-! The common finite-use inventory including actual gauge representation
maps. Carrier ports and multiplicity ports are different nominal objects.
The generator list has no neutral-fermion carrier and no quark/lepton
eigenline pairing map. Source: Def.2.1, Section 4, Prop.4.5. -/
namespace PrimitiveStanding.ReceiverInventory
open Matrix TypedReceiver TensorWires GeneratedUses
noncomputable section
universe u

inductive Port where
  | carrier (s : Sector)
  | multiplicity (s : Sector)
  | higgs
  deriving DecidableEq, Fintype

def Space (I : Type u) : Port → Type u
  | .carrier s => CarrierIndex I s
  | .multiplicity s => Copy s I
  | .higgs => ULift.{u} (Fin 2)

variable {I : Type u} [Fintype I] [DecidableEq I]

instance portFintype (p : Port) : Fintype (Space I p) := by
  cases p <;> dsimp [Space] <;> infer_instance

instance portDecidableEq (p : Port) : DecidableEq (Space I p) := by
  cases p <;> dsimp [Space] <;> infer_instance

abbrev mult (s : Sector) := Shape.atom (Port.multiplicity s)
abbrev carrier (s : Sector) := Shape.atom (Port.carrier s)
abbrev higgs := Shape.atom Port.higgs

inductive Generator (I : Type u) : Shape Port → Shape Port → Type (max u 0) where
  | gauge (s : Sector) (g : GaugeReceiver.Gauge) : Generator I (carrier s) (carrier s)
  | higgsGauge (g : GaugeReceiver.Gauge) : Generator I higgs higgs
  | up : Generator I (mult .quarkLeft) (mult .upRight)
  | down : Generator I (mult .quarkLeft) (mult .downRight)
  | charged : Generator I (mult .leptonLeft) (mult .chargedRight)
  | neutral : Generator I (.dual (mult .leptonLeft)) (mult .leptonLeft)
  | quarkProjector (i : Copy .quarkLeft I) : Generator I (mult .quarkLeft) (mult .quarkLeft)
  | leptonProjector (i : Copy .leptonLeft I) : Generator I (mult .leptonLeft) (mult .leptonLeft)
  | propagation (L E : ℝ) : Generator I (mult .leptonLeft) (mult .leptonLeft)
  | higgsFixation : Generator I higgs .unit
  | weakPairing : Generator I .unit (.tensor higgs higgs)
  | upAttachment : Generator I .unit
      (.tensor (.dual (carrier .quarkLeft)) (.tensor (.dual higgs) (carrier .upRight)))
  | downAttachment : Generator I .unit
      (.tensor (.dual (carrier .quarkLeft)) (.tensor higgs (carrier .downRight)))
  | chargedAttachment : Generator I .unit
      (.tensor (.dual (carrier .leptonLeft)) (.tensor higgs (carrier .chargedRight)))
  | weinbergAttachment : Generator I .unit
      (.tensor (.tensor higgs (carrier .leptonLeft)) (.tensor higgs (carrier .leptonLeft)))

def interpret (c : Cochain I Phase) (v μ : ℝ) : Interpretation (Space I) (Generator I) := by
  classical
  intro a b g
  cases g with
  | gauge s g => exact some (GaugeReceiver.representation (I := I) s g)
  | higgsGauge g => exact some ((GaugeReceiver.character 3 g •
      (GaugeReceiver.weak g : Matrix (Fin 2) (Fin 2) ℂ)).submatrix ULift.down ULift.down)
  | up => exact some SharedMatrixPacket.Yu
  | down => exact some (TypedReceiver.downYukawa c UniformResponse.chosenDiagonal)
  | charged => exact some SharedMatrixPacket.Ye
  | neutral => exact (if 0 < v ∧ 0 < μ then
      some (NeutralResponse.coefficient (I := Copy .leptonLeft I) μ v) else none)
  | quarkProjector i => exact some (UniformResponse.occurrence i)
  | leptonProjector i => exact some (UniformResponse.occurrence i)
  | propagation L E => exact (if 0 < E ∧ 0 < μ then
      some (CoherentBoundary.evolution (I := Copy .leptonLeft I)
        (CoherentBoundary.propagationTime μ L E) :
          Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) else none)
  | higgsFixation => exact (if 0 < v then some
      (fun i _ => if i.down = 1 then ((v / Real.sqrt 2 : ℝ) : ℂ) else 0) else none)
  | weakPairing => exact some (fun _ p =>
      if p.1.down = 0 ∧ p.2.down = 1 then 1 else
        if p.1.down = 1 ∧ p.2.down = 0 then -1 else 0)
  | upAttachment => exact some (FullAttachments.up SharedMatrixPacket.Yu)
  | downAttachment => exact some (FullAttachments.down
      (TypedReceiver.downYukawa c UniformResponse.chosenDiagonal))
  | chargedAttachment => exact some (FullAttachments.charged SharedMatrixPacket.Ye)
  | weinbergAttachment => exact (if 0 < v ∧ 0 < μ then
      some (FullAttachments.weinberg (NeutralResponse.coefficient μ v)) else none)

theorem finite_use_receipt (c : Cochain I Phase) (v μ : ℝ)
    (U : ∀ p : Port, Matrix.unitaryGroup (Space I p) ℂ) {a b}
    (e : Use (Generator I) a b) :
    eval (Space I) (transport (Space I) U (interpret c v μ)) e =
      (eval (Space I) (interpret c v μ) e).map
        (MatrixTransport.act (frame (Space I) U a) (frame (Space I) U b)) :=
  eval_transport (Space I) U (interpret c v μ) e

theorem domains_preserved (c : Cochain I Phase) (v μ : ℝ)
    (U : ∀ p : Port, Matrix.unitaryGroup (Space I p) ℂ) {a b}
    (e : Use (Generator I) a b) :
    eval (Space I) (transport (Space I) U (interpret c v μ)) e = none ↔
      eval (Space I) (interpret c v μ) e = none :=
  failure_preserved (Space I) U (interpret c v μ) e

end
end PrimitiveStanding.ReceiverInventory
