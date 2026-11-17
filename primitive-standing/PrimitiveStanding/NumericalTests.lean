import PrimitiveStanding.NumericalReceipt
import PrimitiveStanding.NumericalOccupation
import PrimitiveStanding.EndpointTests

/-! Exact numerical physical nonvacuity, full original interval endpoint,
actual successful/failing uses, incompatible marginals and lawful record
transport. No expected count is inserted into an admission predicate. -/
namespace PrimitiveStanding.NumericalTests
open Matrix TypedReceiver TensorWires GeneratedUses ReceiverInventory NumericalSource
noncomputable section

def positive := NumericalReceipt.manuscriptPositive EndpointTests.testLicensing EndpointTests.received

theorem original_certificate : Nonempty (ManuscriptCertificate.Closed.{0,0,0} EndpointTests.testLicensing
    (NumericalReceipt.otherModels EndpointTests.testLicensing)
    (JointArchitecture.template EndpointTests.testLicensing EndpointTests.received
      (SourceCorrespondence.additional (NumericalReceipt.otherModels EndpointTests.testLicensing))) 3) := ⟨positive⟩

theorem actual_physical_inventory_card : Nat.card NumericalOccupation.Inventory = 3 :=
  NumericalOccupation.inventory_card

theorem original_upper_endpoint (i j : L) (hij : i ≠ j) :
    0 < (readout (1/100) i j).re :=
  NumericalReceipt.simultaneous_boundary (1/100) (by norm_num) le_rfl i j hij

theorem actual_loop_use :
    eval (Space (Fin 3)) (inventory point)
      (ReceiverQuestions.loop (.position 0) (.position 1) (.position 2)) =
      some (fun _ _ => Complex.I) := NumericalReceipt.loop_answer point

theorem actual_boundary_use :
    eval (Space (Fin 3)) (inventory point)
      (ReceiverQuestions.boundary (1/50) 1 (.position 0) (.position 1)) =
      some (fun _ _ => readout (1/100) (.position 0) (.position 1)) := by
  rw [NumericalReceipt.boundary_answer point point_admitted (1/50) 1 (by norm_num)]
  norm_num [point,CoherentBoundary.propagationTime]

theorem bad_energy_is_failure :
    eval (Space (Fin 3)) (inventory point)
      (ReceiverQuestions.boundary 1 0 (.position 0) (.position 1)) = none :=
  NumericalReceipt.bad_energy point 1 0 le_rfl _ _

theorem zero_time_successful_zero : readout 0 (.position 0) (.position 1) = 0 := by
  rw [NumericalReceipt.readout_original,NumericalBoundary.readout_eq,NumericalBoundary.evolution_zero]
  norm_num [Matrix.one_apply]

def doubled : Parameters := { point with mu := 2 }
theorem doubled_admitted : Admitted doubled := by norm_num [Admitted,doubled,point]

def mixed : (PhysicalSource.diagram (I := Fin 3)).Values
  | .gram => some ((4 : ℂ) • response)
  | v => values point v

theorem gram_is_admitted_marginal :
    ∃ p, Admitted p ∧ mixed .gram = values p .gram := by
  refine ⟨doubled,doubled_admitted,?_⟩
  norm_num [mixed,values,doubled]

theorem mixed_no_joint_source :
    ¬Nonempty ((PhysicalSource.diagram (I := Fin 3)).Realization mixed) := by
  apply SourceCone.Diagram.no_realization_of_mismatch _ mixed PhysicalSource.Arrow.response_gram
  intro he
  change some ((point.mu^2 : ℂ) • response) = some ((4 : ℂ) • response) at he
  have hm := Option.some.inj he
  have hx := congrFun (congrFun hm (Copy.position (s := Sector.leptonLeft) (0 : Fin 3)))
    (Copy.position (s := Sector.leptonLeft) (0 : Fin 3))
  norm_num [point,response,displayedMap,displayEquiv,NumericalBoundary.N,PacketAlgebra.N₀] at hx

theorem original_translation_retains_packet :
    positive.physical = (NumericalReceipt.positive EndpointTests.testLicensing EndpointTests.received).physical := rfl

theorem lawful_relabel_retains_packet
    (τ : Equiv.Perm (JointArchitecture.Role EndpointTests.testLicensing EndpointTests.received
      (SourceCorrespondence.additional (NumericalReceipt.otherModels EndpointTests.testLicensing)))) :
    (SourceCorrespondence.relabel EndpointTests.testLicensing EndpointTests.received
      (NumericalReceipt.positive EndpointTests.testLicensing EndpointTests.received) τ).physical =
      (NumericalReceipt.positive EndpointTests.testLicensing EndpointTests.received).physical :=
  SourceCorrespondence.relabel_retains_record _ _ _ _

end
end PrimitiveStanding.NumericalTests
