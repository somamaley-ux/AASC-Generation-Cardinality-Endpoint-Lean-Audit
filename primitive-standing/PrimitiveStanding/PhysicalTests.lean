import PrimitiveStanding.PacketUses
import PrimitiveStanding.PhysicalQuotient

namespace PrimitiveStanding.PhysicalTests
open Matrix TypedReceiver TensorWires GeneratedUses
open scoped MatrixOrder ComplexOrder
noncomputable section

/-- The uniform receiver does not secretly restrict its input to three. -/
theorem four_response_positive (c : Cochain (Fin 4) Phase) :
    (UniformResponse.response c UniformResponse.chosenDiagonal).PosDef :=
  UniformResponse.chosen_response_posDef c

theorem four_inventory_card : Nat.card (SharedMatrixPacket.quarkInventory (I := Fin 4)) = 4 := by
  classical
  let e := SharedMatrixPacket.quarkInventoryEquiv (I := Fin 4)
  exact (Nat.card_congr e).symm.trans (by simp)

theorem live_response_not_CP : ¬ PhysicalQuotient.WeakCP
    (SharedMatrixPacket.upDiagonal (I := Fin 3)) UniformResponse.chosenDiagonal
    (singleEdge (0 : Fin 3) 1 (by decide) quarterTurn) := by
  have ha := SharedMatrixPacket.upDiagonal_injective (I := Fin 3)
  intro h
  exact ((PhysicalQuotient.weakCP_iff_not_live _ ha _ _).mp h) phaseWitness_live

theorem zero_time_no_transfer (i j : Fin 4) (h : i ≠ j) :
    CoherentBoundary.readout 0 i j = 0 := by
  rw [CoherentBoundary.readout_eq,CoherentBoundary.evolution_zero]
  simp [Ne.symm h]

theorem four_common_transfer {i j : Fin 4} (h : i ≠ j) :
    0 < (CoherentBoundary.readout (1/128) i j).re := by
  apply CoherentBoundary.readout_positive
  · norm_num
  · norm_num
  · exact h

theorem inverse_zero_fails : MatrixTransport.inverse (0 : Matrix (Fin 1) (Fin 1) ℂ) = none := by
  classical
  unfold MatrixTransport.inverse
  rw [dif_neg]
  rintro ⟨N,hN,_⟩
  have h := congrFun (congrFun hN 0) 0
  norm_num at h

/-- Equal cardinality does not repair a nominal quark/lepton type mismatch. -/
theorem sector_mismatch_fails (c : Cochain (Fin 3) Phase) :
    eval (PacketUses.Space (Fin 3)) (PacketUses.interpret c 1 1)
      (checkedCompose (Use.generator (PacketUses.Generator.up (I := Fin 3)))
        (Use.generator (PacketUses.Generator.charged (I := Fin 3)))) = none := by
  apply mismatch_fails
  decide

theorem zero_energy_failure (c : Cochain (Fin 3) Phase) :
    eval (PacketUses.Space (Fin 3)) (PacketUses.interpret c 1 1)
      (Use.generator (PacketUses.Generator.propagation 1 0)) = none :=
  PacketUses.propagation_bad_energy c 1 1 1 0 le_rfl

theorem failure_transport (c : Cochain (Fin 3) Phase)
    (U : ∀ s : Sector, Matrix.unitaryGroup (Copy s (Fin 3)) ℂ) :
    eval (PacketUses.Space (Fin 3))
      (transport (PacketUses.Space (Fin 3)) U (PacketUses.interpret c 1 1))
      (Use.generator (PacketUses.Generator.propagation 1 0)) = none := by
  apply (failure_preserved _ U _ _).mpr
  exact zero_energy_failure c

end
end PrimitiveStanding.PhysicalTests
