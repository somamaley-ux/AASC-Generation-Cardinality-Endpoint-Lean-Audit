import PrimitiveStanding.GeneratedUses
import PrimitiveStanding.SharedMatrixPacket

/-! An actual charged/neutral/boundary generator inventory in the finite
grammar of Proposition 4.5. Source pp.5-7,14-18 and Companion contracts
SEP26-ABF2EDE4D476661D76 / SEP26-13A6F55161C37F706C consulted.
Gauge representation/bridge licensing is a separate receiving obligation. -/
namespace PrimitiveStanding.PacketUses
open Matrix TypedReceiver TensorWires GeneratedUses
universe u
noncomputable section
variable {I : Type u} [Fintype I] [DecidableEq I]

abbrev Space (I : Type u) (s : Sector) := Copy s I
abbrev atom := Shape.atom (S := Sector)

inductive Generator (I : Type u) : Shape Sector → Shape Sector → Type u where
  | up : Generator I (atom .quarkLeft) (atom .upRight)
  | down : Generator I (atom .quarkLeft) (atom .downRight)
  | charged : Generator I (atom .leptonLeft) (atom .chargedRight)
  | neutral : Generator I (.dual (atom .leptonLeft)) (atom .leptonLeft)
  | quarkProjector (i : Copy .quarkLeft I) : Generator I (atom .quarkLeft) (atom .quarkLeft)
  | leptonProjector (i : Copy .leptonLeft I) : Generator I (atom .leptonLeft) (atom .leptonLeft)
  | propagation (L E : ℝ) : Generator I (atom .leptonLeft) (atom .leptonLeft)

def interpret (c : Cochain I Phase) (v μ : ℝ) : Interpretation (Space I) (Generator I) := by
  classical
  intro a b g
  cases g with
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

def downResponse : Use (Generator I) (atom .quarkLeft) (atom .quarkLeft) :=
  .compose (.generator .down) (.adjoint (.generator .down))

def pairUse (i j : Copy .quarkLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.generator (.quarkProjector i)) downResponse)
    (.generator (.quarkProjector j))) downResponse)

def loopUse (i j k : Copy .quarkLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.compose (.compose
    (.generator (.quarkProjector i)) downResponse) (.generator (.quarkProjector j)))
      downResponse) (.generator (.quarkProjector k))) downResponse)

def boundaryUse (L E : ℝ) (i j : Copy .leptonLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.generator (.leptonProjector j))
    (.generator (.propagation L E))) (.generator (.leptonProjector i)))
      (.adjoint (.generator (.propagation L E))))

theorem downResponse_eval (c : Cochain I Phase) (v μ : ℝ) :
    eval (Space I) (interpret c v μ) downResponse = some
      (displayedMap .quarkLeft .quarkLeft (UniformResponse.response c UniformResponse.chosenDiagonal)) := by
  simp only [downResponse,eval,interpret,Option.bind_some,Option.map_some,
    TypedReceiver.downYukawa_response c _ UniformResponse.chosenDiagonal_admissible]

theorem propagation_bad_energy (c : Cochain I Phase) (v μ L E : ℝ) (hE : E ≤ 0) :
    eval (Space I) (interpret c v μ) (.generator (.propagation L E)) = none := by
  classical
  simp only [eval,interpret]
  rw [if_neg (fun h => (not_lt_of_ge hE) h.1)]

theorem neutral_same_higgs (c : Cochain I Phase) (v μ : ℝ) (hv : 0 < v) (hμ : 0 < μ) :
    (eval (Space I) (interpret c v μ) (.generator .neutral)).map
      (fun κ => (((v^2/2 : ℝ) : ℂ) • κ)) =
      some (NeutralResponse.mass (I := Copy .leptonLeft I) μ) := by
  classical
  simp only [eval,interpret,if_pos (show 0 < v ∧ 0 < μ from ⟨hv,hμ⟩),Option.map_some,
    NeutralResponse.common_higgs_fixation μ v hv]

theorem boundaryUse_eval (c : Cochain I Phase) (v μ L E : ℝ) (hμ : 0 < μ) (hE : 0 < E)
    (i j : Copy .leptonLeft I) :
    eval (Space I) (interpret c v μ) (boundaryUse L E i j) = some
      (fun _ _ => CoherentBoundary.readout (CoherentBoundary.propagationTime μ L E) i j) := by
  classical
  simp only [boundaryUse,eval,interpret,if_pos (show 0 < E ∧ 0 < μ from ⟨hE,hμ⟩),Option.bind_some,Option.map_some]
  rfl

theorem all_finite_uses_covariant (c : Cochain I Phase) (v μ : ℝ)
    (U : ∀ s : Sector, Matrix.unitaryGroup (Copy s I) ℂ) {a b}
    (e : Use (Generator I) a b) :
    eval (Space I) (transport (Space I) U (interpret c v μ)) e =
      (eval (Space I) (interpret c v μ) e).map
        (MatrixTransport.act (frame (Space I) U a) (frame (Space I) U b)) :=
  eval_transport (Space I) U (interpret c v μ) e

/-- The neutral tensor uses the dual lepton target action. It is not
mistakenly transported by the endomorphism conjugation rule. -/
theorem neutral_transport (c : Cochain I Phase) (v μ : ℝ)
    (U : ∀ s : Sector, Matrix.unitaryGroup (Copy s I) ℂ) :
    transport (Space I) U (interpret c v μ) Generator.neutral =
      (interpret c v μ Generator.neutral).map
        (MatrixTransport.act (TensorWires.conjugateFrame (U .leptonLeft)) (U .leptonLeft)) := rfl

end
end PrimitiveStanding.PacketUses
