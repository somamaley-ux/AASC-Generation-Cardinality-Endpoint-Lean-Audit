import PrimitiveStanding
import PrimitiveStanding.Tests
import PrimitiveStanding.PhysicalTests
import PrimitiveStanding.JointTests
import PrimitiveStanding.EndpointTests
import PrimitiveStanding.WireTests
import PrimitiveStanding.GeneralManuscriptTests
import PrimitiveStanding.NumericalTests
import PrimitiveStanding.AuxiliaryTests
import PrimitiveStanding.SourceAuditTests
import Lean.Util.CollectAxioms

/-! Enforced audit: every declaration in the new namespace, rather than only
selected endpoint anchors. Any extra axiom causes elaboration to fail. -/
open Lean Elab Command in
elab "#audit_primitive" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (n,_) in env.constants.toList do
    if (`PrimitiveStanding).isPrefixOf n then
      let (_, next) := ((Lean.CollectAxioms.collect n).run env).run state
      for a in next.axioms do
        unless allowed.contains a do
          throwError "Disallowed axiom {a} in {n}"
      state := next
      checked := checked + 1
  logInfo m!"AXIOM_ALLOWLIST_PASS: {checked} project declarations; allowlist propext, Classical.choice, Quot.sound"

#audit_primitive

open Lean Elab Command in
elab "#audit_dependencies " n:ident : command => do
  let env ← getEnv
  let anchor := n.getId
  let (_, s) := ((Lean.CollectAxioms.collect anchor).run env).run {}
  let own := s.visited.toList.filter (fun d => (`PrimitiveStanding).isPrefixOf d)
  for d in s.visited.toList do
    if (`GenerationCardinality).isPrefixOf d then
      throwError "Legacy dependency {d} in {anchor}"
    if (#[``PrimitiveStanding.SourceCorrespondence.closed_iff,
        ``PrimitiveStanding.ManuscriptCertificate.closed_iff,
        ``PrimitiveStanding.P0Reception.closed_original_route,
        ``PrimitiveStanding.GeneralJoint.original_closed_iff]).contains anchor &&
        ((`PrimitiveStanding.RealRank).isPrefixOf d ||
         (`PrimitiveStanding.CompleteRank).isPrefixOf d) then
      throwError "Count depends on downstream rank theorem {d}"
    if anchor == ``PrimitiveStanding.P0Reception.closed_original_route &&
        (#[``PrimitiveStanding.SourceCorrespondence.closed_iff,
          ``PrimitiveStanding.ManuscriptCertificate.closed_iff]).contains d then
      throwError "Original route depends on a specialized endpoint {d}"
  logInfo m!"DEPENDENCY_CHAIN_PASS {anchor}: {String.intercalate ", " (own.map toString)}"

#audit_dependencies PrimitiveStanding.SourceCorrespondence.closed_iff
#audit_dependencies PrimitiveStanding.SourceCorrespondence.positive
#audit_dependencies PrimitiveStanding.RealRank.role_finrank
#audit_dependencies PrimitiveStanding.ManuscriptCertificate.closed_iff
#audit_dependencies PrimitiveStanding.NumericalReceipt.manuscriptPositive
#audit_dependencies PrimitiveStanding.GeneralJoint.original_closed_iff
#audit_dependencies PrimitiveStanding.P0Reception.closed_original_route
#audit_dependencies PrimitiveStanding.NumericalOccupation.roleEquiv
#audit_dependencies PrimitiveStanding.CompleteRank.integral_free_rank
#audit_dependencies PrimitiveStanding.CompleteRank.finrank_complete
#audit_dependencies PrimitiveStanding.DecoratedAction.matching_orientation_orbit
#audit_dependencies PrimitiveStanding.OperatorRemainder.uniform_remainder_bound
#audit_dependencies PrimitiveStanding.OperatorRemainder.numerical_remainder_bound
#audit_dependencies PrimitiveStanding.DiracCP.received_yukawa_cp
#audit_dependencies PrimitiveStanding.LoopReaders.physical_loop_factorization
#audit_dependencies PrimitiveStanding.UseProfileDescent.unique_profile_descent

#check PrimitiveStanding.DiracCP.yukawa_iff_response
#check PrimitiveStanding.DiracCP.displayed_yukawa_cp
#check PrimitiveStanding.DiracCP.received_yukawa_cp
#check PrimitiveStanding.DiracCP.numerical_yukawa_cp_violated
#check PrimitiveStanding.CoefficientTransport.circleQuotient
#check PrimitiveStanding.CoefficientTransport.physical_reader
#check PrimitiveStanding.LoopReaders.physical_loop_factorization
#check PrimitiveStanding.UseProfileDescent.profile_descent_iff
#check PrimitiveStanding.ReceivingScope.complementary_response
#check PrimitiveStanding.ReceivingScope.capacity_and_current
#print PrimitiveStanding.GeneralJoint.Reception
#print PrimitiveStanding.GeneralTemplate.Uniform
#print PrimitiveStanding.SourceCorrespondence.OtherModels

#print PrimitiveStanding.InheritedLicensing.Interface
#print PrimitiveStanding.InheritedLicensing.Received
#check PrimitiveStanding.CompleteRank.coordinatesFinite
#check PrimitiveStanding.CompleteRank.integralBasis
#check PrimitiveStanding.CompleteRank.finrank_complete
#check PrimitiveStanding.CompleteRank.integral_finrank_complete
#check PrimitiveStanding.DecoratedAction.orientationPreserving_eq
#check PrimitiveStanding.DecoratedAction.matching_orientation_orbit
#check PrimitiveStanding.OperatorRemainder.uniform_response_bound
#check PrimitiveStanding.OperatorRemainder.uniform_remainder_bound
#check PrimitiveStanding.OperatorRemainder.numerical_remainder_bound

#check PrimitiveStanding.quotient_eq_zero_iff_triangles
#check PrimitiveStanding.capacity_iff
#check PrimitiveStanding.reversal_capacity_iff
#check PrimitiveStanding.minimal_live_iff_three
#check PrimitiveStanding.deletion_minimal_iff_three
#check PrimitiveStanding.three_positions_card
#check PrimitiveStanding.no_infinite_minimal_live
#check PrimitiveStanding.comparison_live_union_full
#check PrimitiveStanding.complete_comparison_assignment_three
#check PrimitiveStanding.complete_comparison_iff_three
#check PrimitiveStanding.ConditionalJoint.primitive_iff_three_under_uniform_receipt
#check PrimitiveStanding.triangleCoordinate
#check PrimitiveStanding.phaseWitness_live
#check PrimitiveStanding.PacketAlgebra.shared_multiplicity
#check PrimitiveStanding.PacketAlgebra.commutator_cube
#check PrimitiveStanding.GroundedAuthority.conservative_closure
#check PrimitiveStanding.ReaderDescent.descent_iff_fibre_constant
#check PrimitiveStanding.UniformResponse.charged_receipt
#check PrimitiveStanding.SeparatedSpectrum.chosen_response_simple
#check PrimitiveStanding.IntrinsicProjectors.inventoryEquiv
#check PrimitiveStanding.NeutralResponse.response_simple
#check PrimitiveStanding.NeutralResponse.common_higgs_fixation
#check PrimitiveStanding.CoherentBoundary.evolution_eq_exp
#check PrimitiveStanding.CoherentBoundary.simultaneous_transfer
#check PrimitiveStanding.CoherentBoundary.readout_positive
#check PrimitiveStanding.PhysicalQuotient.weak_iff_class
#check PrimitiveStanding.PhysicalQuotient.weakCP_iff_double_zero
#check PrimitiveStanding.GeneratedUses.eval_transport
#check PrimitiveStanding.GeneratedUses.failure_preserved
#check PrimitiveStanding.SharedMatrixPacket.uniform_matrix_receipt
#check PrimitiveStanding.PacketUses.all_finite_uses_covariant
#check PrimitiveStanding.PacketUses.neutral_transport
#check PrimitiveStanding.PhysicalTests.four_inventory_card
#check PrimitiveStanding.GaugeReceiver.representation
#check PrimitiveStanding.GaugeReceiver.representation_unitary
#check PrimitiveStanding.CentralKernel.central_trivial
#check PrimitiveStanding.GaugeContractions.weinberg_gauge_invariant
#check PrimitiveStanding.ReceiverInventory.finite_use_receipt
#check PrimitiveStanding.PositiveMatrixReceiver.admitted_holonomy_use
#check PrimitiveStanding.PositiveMatrixReceiver.charged_joint
#check PrimitiveStanding.PositiveMatrixReceiver.same_point_neutral
#check PrimitiveStanding.PositiveMatrixReceiver.same_point_boundary
#print axioms PrimitiveStanding.minimal_live_iff_three
#print axioms PrimitiveStanding.reversal_capacity_iff
#print axioms PrimitiveStanding.phaseWitness_minimal
#print axioms PrimitiveStanding.PacketAlgebra.commutator_cube
#print axioms PrimitiveStanding.Tests.four_not_complete

#check PrimitiveStanding.InheritedLicensing.Received
#check PrimitiveStanding.PhysicalReceipt.construct
#check PrimitiveStanding.PhysicalReceipt.reversal_sensitive_use
#check PrimitiveStanding.MatrixGeneration.full_algebra
#check PrimitiveStanding.MassDetails.charged_scaled
#check PrimitiveStanding.PhysicalSource.compatible
#check PrimitiveStanding.JointTests.incompatible_joint
#check PrimitiveStanding.WireReindex.natural
#check PrimitiveStanding.WireTests.first_factor_result
#check PrimitiveStanding.AttachmentMeaning.up_reconstruction
#check PrimitiveStanding.AttachmentMeaning.down_reconstruction
#check PrimitiveStanding.AttachmentMeaning.charged_reconstruction
#check PrimitiveStanding.AttachmentMeaning.weinberg_reconstruction
#check PrimitiveStanding.SelectorObstruction.no_equivariant_selector
#check PrimitiveStanding.JointArchitecture.minimal_iff
#check PrimitiveStanding.JointArchitecture.template_card
#check PrimitiveStanding.ClosedOccupation.full_live_union
#check PrimitiveStanding.ClosedOccupation.homogeneous_orbit
#check PrimitiveStanding.PhysicalOccupation.completeBijection
#check PrimitiveStanding.PhysicalOccupation.resolution
#check PrimitiveStanding.IntrinsicTransport.transformedInventoryEquiv
#check PrimitiveStanding.IntrinsicTransport.resolution_under_basis
#check PrimitiveStanding.SourceCorrespondence.adequate_iff
#check PrimitiveStanding.SourceCorrespondence.record_complete
#check PrimitiveStanding.SourceCorrespondence.minimal_iff_three
#check PrimitiveStanding.SourceCorrespondence.closed_iff
#check PrimitiveStanding.SourceCorrespondence.positive
#check PrimitiveStanding.SourceCorrespondence.relabel_retains_record
#check PrimitiveStanding.SourceCorrespondence.primitive_iff_three
#check PrimitiveStanding.SourceCorrespondence.relational_count
#check PrimitiveStanding.SourceCorrespondence.physical_occupants_three
#check PrimitiveStanding.SourceCorrespondence.other_reader_exact
#check PrimitiveStanding.RealRank.roleQuotient
#check PrimitiveStanding.RealRank.roleReal
#check PrimitiveStanding.RealRank.roleCircle
#check PrimitiveStanding.RealRank.role_finrank
#print axioms PrimitiveStanding.SourceCorrespondence.closed_iff
#print axioms PrimitiveStanding.SourceCorrespondence.positive
#print axioms PrimitiveStanding.RealRank.role_finrank

#check PrimitiveStanding.GeneralJoint.Reception
#check PrimitiveStanding.GeneralJoint.minimal_iff_three
#check PrimitiveStanding.GeneralJoint.least_cardinality
#check PrimitiveStanding.GeneralJoint.ordinary_capacity_least
#check PrimitiveStanding.GeneralJoint.reversal_capacity_least
#check PrimitiveStanding.GeneralJoint.minimum_of_bounds
#check PrimitiveStanding.GeneralJoint.capacity_minimal_iff_three
#check PrimitiveStanding.GeneralJoint.original_closed_iff
#check PrimitiveStanding.GeneralJoint.original_closed_iff_minimum
#check PrimitiveStanding.GeneralTemplate.Uniform
#check PrimitiveStanding.GeneralTemplate.minimal_iff
#check PrimitiveStanding.GeneralTemplate.all_isomorphic
#check PrimitiveStanding.GeneralTemplate.full_live_union
#check PrimitiveStanding.GeneralTemplate.complete_iff_three
#check PrimitiveStanding.GeneralTemplate.homogeneous_orbit
#check PrimitiveStanding.GeneralCapacity.least_cardinality
#check PrimitiveStanding.GeneralCapacity.full_live_union
#check PrimitiveStanding.GeneralCapacity.complete_iff_three
#check PrimitiveStanding.GeneralCapacity.homogeneous_orbit
#check PrimitiveStanding.GeneralEnrichment.family_iff
#check PrimitiveStanding.GeneralEnrichment.lost_original_distinction
#check PrimitiveStanding.ManuscriptCertificate.exists_iff_encoded
#check PrimitiveStanding.ManuscriptCertificate.certificateEquiv
#check PrimitiveStanding.ManuscriptCertificate.standing_occupation
#check PrimitiveStanding.ManuscriptCertificate.closed_iff
#check PrimitiveStanding.ManuscriptCertificate.interpret_retains_record
#check PrimitiveStanding.ManuscriptCertificate.receive_retains_record
#check PrimitiveStanding.NumericalBoundary.O_det_one
#check PrimitiveStanding.NumericalBoundary.N_spectrum
#check PrimitiveStanding.NumericalBoundary.printed_remainder_bound
#check PrimitiveStanding.NumericalBoundary.simultaneous_transfer
#check PrimitiveStanding.NumericalMass.common_higgs
#check PrimitiveStanding.NumericalSource.compatible
#check PrimitiveStanding.NumericalReceipt.all_equations
#check PrimitiveStanding.NumericalReceipt.loop_answer
#check PrimitiveStanding.NumericalReceipt.construct
#check PrimitiveStanding.NumericalReceipt.manuscriptPositive
#check PrimitiveStanding.GeneralManuscriptTests.not_uniform_reception
#check PrimitiveStanding.NumericalTests.mixed_no_joint_source
#check PrimitiveStanding.P0Reception.uniform
#check PrimitiveStanding.P0Reception.reception
#check PrimitiveStanding.P0Reception.uniform_adequacy
#check PrimitiveStanding.P0Reception.least_cost
#check PrimitiveStanding.P0Reception.no_surplus
#check PrimitiveStanding.P0Reception.closed_original_route
#check PrimitiveStanding.NumericalOccupation.actual_response
#check PrimitiveStanding.NumericalOccupation.full_algebra
#check PrimitiveStanding.NumericalOccupation.roleEquiv
#check PrimitiveStanding.NumericalOccupation.actual_intrinsic
#check PrimitiveStanding.NumericalOccupation.exhausted
#check PrimitiveStanding.NumericalOccupation.orthogonal
#check PrimitiveStanding.NumericalOccupation.resolution
#print axioms PrimitiveStanding.ManuscriptCertificate.closed_iff
#print axioms PrimitiveStanding.NumericalReceipt.manuscriptPositive
#print axioms PrimitiveStanding.GeneralJoint.original_closed_iff
#print axioms PrimitiveStanding.P0Reception.closed_original_route
#print axioms PrimitiveStanding.NumericalOccupation.roleEquiv
