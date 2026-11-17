import PrimitiveStanding.ReceiverInventory
import PrimitiveStanding.GaugeContractions
import PrimitiveStanding.PhysicalQuotient

/-! An admitted live positive matrix receiver at one common parameter point.
This is a concrete nonvacuity theorem for the constructed receiver. It is
deliberately not called ClosedGenCert: the original-duty coverage and
upstream licensing adapter still have to identify its P0 receiving meaning.
Exact Proposition 4.4 / uniform theorem and Companion records consulted. -/
namespace PrimitiveStanding.PositiveMatrixReceiver
open Matrix TypedReceiver TensorWires GeneratedUses
open scoped ComplexOrder MatrixOrder
noncomputable section

def edges : Cochain (Fin 3) Phase := singleEdge 0 1 (by decide) quarterTurn
def packet : Interpretation (ReceiverInventory.Space (Fin 3)) (ReceiverInventory.Generator (Fin 3)) :=
  fun {a b} => ReceiverInventory.interpret edges 1 1 (a := a) (b := b)

theorem live : Live (phaseClass edges) := phaseWitness_live

theorem quarter_response : UniformResponse.phaseExp quarterTurn = Complex.I := by
  unfold UniformResponse.phaseExp quarterTurn
  rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have h : (2 * Real.pi / 1 * (1/4) : ℝ) = Real.pi/2 := by ring
  rw [h]
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I

theorem admitted_holonomy_use : Matrix.trace (UniformResponse.occurrence (0 : Fin 3) *
    UniformResponse.response edges UniformResponse.chosenDiagonal * UniformResponse.occurrence 1 *
    UniformResponse.response edges UniformResponse.chosenDiagonal * UniformResponse.occurrence 2 *
    UniformResponse.response edges UniformResponse.chosenDiagonal) = Complex.I := by
  rw [UniformResponse.triangle_trace edges _ (by decide)]
  unfold edges
  rw [singleEdge_triangle (by decide),quarter_response]

theorem charged_joint :
    (SharedMatrixPacket.A (I := Fin 3)).PosDef ∧
      (SharedMatrixPacket.C (I := Fin 3)).PosDef ∧
      (UniformResponse.response edges UniformResponse.chosenDiagonal).PosDef ∧
      SeparatedSpectrum.SimpleSpectrum (UniformResponse.response edges UniformResponse.chosenDiagonal) :=
  ⟨SharedMatrixPacket.A_posDef,SharedMatrixPacket.C_posDef,
    UniformResponse.chosen_response_posDef edges,SeparatedSpectrum.chosen_response_simple edges⟩

theorem weakCP_violated : ¬ PhysicalQuotient.WeakCP
    (SharedMatrixPacket.upDiagonal (I := Fin 3)) UniformResponse.chosenDiagonal edges := by
  have ha := SharedMatrixPacket.upDiagonal_injective (I := Fin 3)
  intro h
  exact ((PhysicalQuotient.weakCP_iff_not_live _ ha _ _).mp h) live

theorem same_point_neutral :
    (((1/2 : ℝ) : ℂ) • NeutralResponse.coefficient (I := Copy .leptonLeft (Fin 3)) 1 1) =
      NeutralResponse.mass 1 := by
  simpa using NeutralResponse.common_higgs_fixation (I := Copy .leptonLeft (Fin 3)) 1 1 (by norm_num)

theorem same_point_boundary (i j : Copy .leptonLeft (Fin 3)) (h : i ≠ j) :
    0 < (CoherentBoundary.readout (1/72) i j).re := by
  apply CoherentBoundary.readout_positive
  · norm_num
  · have hc : Fintype.card (Copy .leptonLeft (Fin 3)) = 3 :=
      (Fintype.card_congr (displayEquiv .leptonLeft (Fin 3))).trans (by decide)
    rw [hc]
    norm_num
  · exact h

theorem finite_use_covariance (U : ∀ p : ReceiverInventory.Port,
    Matrix.unitaryGroup (ReceiverInventory.Space (Fin 3) p) ℂ) {a b}
    (e : Use (ReceiverInventory.Generator (Fin 3)) a b) :
    eval (ReceiverInventory.Space (Fin 3)) (transport (ReceiverInventory.Space (Fin 3)) U packet) e =
      (eval (ReceiverInventory.Space (Fin 3)) packet e).map
        (MatrixTransport.act (frame (ReceiverInventory.Space (Fin 3)) U a)
          (frame (ReceiverInventory.Space (Fin 3)) U b)) :=
  ReceiverInventory.finite_use_receipt edges 1 1 U e

end
end PrimitiveStanding.PositiveMatrixReceiver
