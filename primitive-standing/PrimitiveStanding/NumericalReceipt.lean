import PrimitiveStanding.NumericalSource
import PrimitiveStanding.SpectrumTransport
import PrimitiveStanding.ManuscriptCertificate

/-! Constructed full receiving certificate at the exact Prop.4.4 point.
Its physical proof fields are discharged below, not imported assumptions.
The additional-model record contains the actual typed numerical receipt.
Only the previously documented upstream formation licenses are received. -/
namespace PrimitiveStanding.NumericalReceipt
open Matrix TypedReceiver TensorWires GeneratedUses ReceiverInventory NumericalSource
open scoped ComplexOrder MatrixOrder
noncomputable section

theorem N_simple : SeparatedSpectrum.SimpleSpectrum NumericalBoundary.N := by
  rw [←NumericalBoundary.response_eq]
  apply SpectrumTransport.simple_act NumericalBoundary.frame
  apply SeparatedSpectrum.diagonal_simple
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [NumericalBoundary.eigenvalues]

theorem readout_original (t : ℝ) (i j : Fin 3) :
    readout t (.position i) (.position j) = NumericalBoundary.readout t i j := by
  have ha : (kernel t).conjTranspose = displayedMap .leptonLeft .leptonLeft
      (NumericalBoundary.evolution t : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose := by
    unfold kernel displayedMap
    rw [Matrix.conjTranspose_submatrix]
  unfold readout
  rw [ha,ReceiverQuestions.occurrence_display,ReceiverQuestions.occurrence_display,kernel,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,
    ReceiverQuestions.displayed_trace]
  rfl

theorem simultaneous_boundary (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/100)
    (i j : L) (hij : i ≠ j) : 0 < (readout t i j).re := by
  cases i with | position i =>
    cases j with | position j =>
      rw [readout_original]
      exact NumericalBoundary.readout_positive t ht hs
        (fun he => hij (congrArg (Copy.position (s := Sector.leptonLeft)) he))

theorem response_answer (p : Parameters) :
    eval (Space (Fin 3)) (inventory p) ReceiverQuestions.response =
      some (displayedMap .quarkLeft .quarkLeft PacketAlgebra.B) := by
  change some (NumericalCharged.Yd*NumericalCharged.Yd.conjTranspose) = _
  rw [NumericalCharged.Yd_response]

theorem pair_answer (p : Parameters) (i j : Fin 3) (hij : i ≠ j) :
    eval (Space (Fin 3)) (inventory p) (ReceiverQuestions.pair (.position i) (.position j)) =
      some (fun _ _ => (1 : ℂ)) := by
  simp only [ReceiverQuestions.pair,eval,response_answer,inventory,interpret,
    Option.bind_some,Option.map_some]
  rw [ReceiverQuestions.occurrence_display,ReceiverQuestions.occurrence_display,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,
    ReceiverQuestions.displayed_trace]
  change some (fun _ _ => (PacketAlgebra.P i*PacketAlgebra.B*PacketAlgebra.P j*PacketAlgebra.B).trace) = _
  rw [PacketAlgebra.pair_response i j hij]

theorem loop_answer (p : Parameters) :
    eval (Space (Fin 3)) (inventory p) (ReceiverQuestions.loop (.position 0) (.position 1) (.position 2)) =
      some (fun _ _ => Complex.I) := by
  simp only [ReceiverQuestions.loop,eval,response_answer,inventory,interpret,
    Option.bind_some,Option.map_some]
  rw [ReceiverQuestions.occurrence_display,ReceiverQuestions.occurrence_display,
    ReceiverQuestions.occurrence_display,HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,
    ReceiverQuestions.displayed_trace]
  change some (fun _ _ => (PacketAlgebra.P 0*PacketAlgebra.B*PacketAlgebra.P 1*PacketAlgebra.B*
    PacketAlgebra.P 2*PacketAlgebra.B).trace) = _
  rw [PacketAlgebra.triangle_response]

theorem boundary_answer (p : Parameters) (hp : Admitted p) (l E : ℝ) (hE : 0 < E) (i j : L) :
    eval (Space (Fin 3)) (inventory p) (ReceiverQuestions.boundary l E i j) =
      some (fun _ _ => readout (CoherentBoundary.propagationTime p.mu l E) i j) := by
  simp only [ReceiverQuestions.boundary,eval,inventory,interpret,
    if_pos (show 0 < E ∧ 0 < p.mu from ⟨hE,hp.2.1⟩),Option.bind_some,Option.map_some]
  rfl

theorem bad_energy (p : Parameters) (l E : ℝ) (hE : E ≤ 0) (i j : L) :
    eval (Space (Fin 3)) (inventory p) (ReceiverQuestions.boundary l E i j) = none := by
  simp only [ReceiverQuestions.boundary,eval,inventory,interpret,
    if_neg (fun h : 0 < E ∧ 0 < p.mu => (not_lt_of_ge hE) h.1),
    Option.map_some,Option.bind_some,Option.map_none,Option.bind_none]

def Bridge (p : Parameters) : Prop :=
  (∀ g h q u, YukawaPacket.up NumericalCharged.Yu (GaugeContractions.higgsTransform g h)
    (fun i => YukawaContractions.quarkTransform g (q i))
    (fun i => YukawaContractions.chargedColour 4 g (u i)) = YukawaPacket.up NumericalCharged.Yu h q u) ∧
  (∀ g h q d, YukawaPacket.down NumericalCharged.Yd (GaugeContractions.higgsTransform g h)
    (fun i => YukawaContractions.quarkTransform g (q i))
    (fun i => YukawaContractions.chargedColour (-2) g (d i)) = YukawaPacket.down NumericalCharged.Yd h q d) ∧
  (∀ g h l e, YukawaPacket.charged NumericalCharged.Ye (GaugeContractions.higgsTransform g h)
    (fun i => GaugeContractions.leptonTransform g (l i))
    (fun i => GaugeReceiver.character (-6) g * e i) = YukawaPacket.charged NumericalCharged.Ye h l e) ∧
  (∀ g h l, GaugeContractions.weinberg (neutral p) (GaugeContractions.higgsTransform g h)
    (fun i => GaugeContractions.leptonTransform g (l i)) = GaugeContractions.weinberg (neutral p) h l)

theorem bridge (p : Parameters) : Bridge p :=
  ⟨YukawaPacket.up_invariant _,YukawaPacket.down_invariant _,YukawaPacket.charged_invariant _,
    GaugeContractions.weinberg_gauge_invariant _⟩

def Scaled (v : ℝ) : Prop :=
  let a : ℂ := ((v^2/2 : ℝ) : ℂ);
  (a • PacketAlgebra.A).PosDef ∧ (a • PacketAlgebra.B).PosDef ∧ (a • PacketAlgebra.C).PosDef ∧
  SeparatedSpectrum.SimpleSpectrum (a • PacketAlgebra.A) ∧
  SeparatedSpectrum.SimpleSpectrum (a • PacketAlgebra.B) ∧
  SeparatedSpectrum.SimpleSpectrum (a • PacketAlgebra.C)

theorem scaled (v : ℝ) (hv : 0 < v) : Scaled v := by
  have ha : (0 : ℂ) < ((v^2/2 : ℝ) : ℂ) := by
    exact_mod_cast (div_pos (sq_pos_of_pos hv) (by norm_num : (0 : ℝ)<2))
  exact ⟨NumericalCharged.A_posDef.smul ha,NumericalCharged.B_posDef.smul ha,
    NumericalCharged.C_posDef.smul ha,
    MassDetails.simple_smul _ NumericalCharged.A_simple _ (ne_of_gt ha),
    MassDetails.simple_smul _ NumericalCharged.B_simple _ (ne_of_gt ha),
    MassDetails.simple_smul _ NumericalCharged.C_simple _ (ne_of_gt ha)⟩

def Equations (p : Parameters) : Prop :=
  JointReceiver.Charge (I := Fin 3) ∧ Bridge p ∧
  (PacketAlgebra.A.PosDef ∧ PacketAlgebra.B.PosDef ∧ PacketAlgebra.C.PosDef) ∧
  (SeparatedSpectrum.SimpleSpectrum PacketAlgebra.A ∧ SeparatedSpectrum.SimpleSpectrum PacketAlgebra.B ∧
    SeparatedSpectrum.SimpleSpectrum PacketAlgebra.C ∧ SeparatedSpectrum.SimpleSpectrum NumericalBoundary.N) ∧
  NumericalCharged.Yu*NumericalCharged.Yu.conjTranspose = displayedMap .quarkLeft .quarkLeft PacketAlgebra.A ∧
  NumericalCharged.Yd*NumericalCharged.Yd.conjTranspose = displayedMap .quarkLeft .quarkLeft PacketAlgebra.B ∧
  NumericalCharged.Ye*NumericalCharged.Ye.conjTranspose = displayedMap .leptonLeft .leptonLeft PacketAlgebra.C ∧
  Scaled p.v ∧
  (MatrixTransport.InvertibleMap (HiggsBridge.mass p.v NumericalCharged.Yu) ∧
    MatrixTransport.InvertibleMap (HiggsBridge.mass p.v NumericalCharged.Yd) ∧
    MatrixTransport.InvertibleMap (HiggsBridge.mass p.v NumericalCharged.Ye)) ∧
  (NumericalMass.mass p.mu).conjTranspose * NumericalMass.mass p.mu = (p.mu^2 : ℂ) • NumericalBoundary.N ∧
  (((p.v^2/2 : ℝ) : ℂ) • neutral p) = mass p ∧
  (NumericalMass.coefficient p.mu p.v).transpose = NumericalMass.coefficient p.mu p.v ∧
  MatrixTransport.InvertibleMap (NumericalMass.coefficient p.mu p.v) ∧
  HiggsBridge.vacuum p.v ≠ 0 ∧ HiggsBridge.potential p.ell p.v (HiggsBridge.vacuum p.v) = 0 ∧
  (∀ g h, HiggsBridge.potential p.ell p.v (GaugeContractions.higgsTransform g h) = HiggsBridge.potential p.ell p.v h) ∧
  (∀ h, 0 ≤ HiggsBridge.potential p.ell p.v h) ∧
  AttachmentMeaning.Meanings NumericalCharged.Yu NumericalCharged.Yd NumericalCharged.Ye (neutral p) ∧
  Nonempty ((PhysicalSource.diagram (I := Fin 3)).Realization (values p)) ∧
  (∀ t : ℝ, 0 < t → t ≤ 1/100 → ∀ i j : L, i ≠ j → 0 < (readout t i j).re) ∧
  (∀ (U : ∀ s : Port, Matrix.unitaryGroup (Space (Fin 3) s) ℂ) {a b}
    (e : Use (Generator (Fin 3)) a b),
    eval (Space (Fin 3)) (transport (Space (Fin 3)) U (inventory p)) e =
      (eval (Space (Fin 3)) (inventory p) e).map
        (MatrixTransport.act (frame (Space (Fin 3)) U a) (frame (Space (Fin 3)) U b)))

theorem all_equations (p : Parameters) (hp : Admitted p) : Equations p :=
  ⟨JointReceiver.charge,bridge p,
    ⟨NumericalCharged.A_posDef,NumericalCharged.B_posDef,NumericalCharged.C_posDef⟩,
    ⟨NumericalCharged.A_simple,NumericalCharged.B_simple,NumericalCharged.C_simple,N_simple⟩,
    NumericalCharged.Yu_response,NumericalCharged.Yd_response,NumericalCharged.Ye_response,
    scaled p.v hp.1,NumericalCharged.charged_mass_invertible p.v hp.1,
    NumericalMass.mass_response p.mu,common_higgs p hp,NumericalMass.coefficient_symmetric p.mu p.v,
    NumericalMass.coefficient_invertible p.mu p.v hp.2.1 hp.1,
    HiggsBridge.vacuum_nonzero p.v hp.1,HiggsBridge.vacuum_minimum p.ell p.v,
    HiggsBridge.potential_invariant p.ell p.v,HiggsBridge.potential_nonneg p.ell p.v hp.2.2.1,
    AttachmentMeaning.all_meanings _ _ _ _,⟨realize p hp⟩,simultaneous_boundary,finite_use p⟩

structure Receipt (K : InheritedLicensing.Interface) where
  parameters : Parameters
  admitted : Admitted parameters
  licenses : InheritedLicensing.Received K
  equations : Equations parameters

def construct (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K)
    (p : Parameters) (hp : Admitted p) : Receipt K := ⟨p,hp,licenses,all_equations p hp⟩

/-- This source stores a fully constructed numerical receipt, not a bare
phase token advertised as physical. Its occurrence chart is explicit. -/
def otherModels (K : InheritedLicensing.Interface) : SourceCorrespondence.OtherModels where
  Source I := (I ≃ Fin 3) × Receipt K
  incidence _ := completeComparison _
  comparison s := restrict s.1 (phaseClass NumericalCharged.edges)
  admitted _ := True

def positive (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K) :
    SourceCorrespondence.Certificate K licenses (otherModels K) 3 where
  Carrier := Fin 3
  phase := phaseClass NumericalCharged.edges
  cardinal := by simp
  live := NumericalCharged.live
  assignment := ClosedOccupation.atThree K licenses (SourceCorrespondence.additional (otherModels K))
    _ NumericalCharged.live ⟨Equiv.refl _⟩
  complete := ClosedOccupation.atThree_complete K licenses (SourceCorrespondence.additional (otherModels K))
    _ NumericalCharged.live ⟨Equiv.refl _⟩
  physical := .other (Equiv.refl _,construct K licenses point point_admitted) trivial
    (completeComparison_complete _) (by
      change restrict (Equiv.refl (Fin 3)) (phaseClass NumericalCharged.edges) = phaseClass NumericalCharged.edges
      apply triangleReader_injective
      funext i j k
      simp only [reader_restrict,Equiv.refl_apply])

def manuscriptPositive (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K) :
    ManuscriptCertificate.Closed K (otherModels K)
      (JointArchitecture.template K licenses (SourceCorrespondence.additional (otherModels K))) 3 :=
  ManuscriptCertificate.receive K licenses (otherModels K) _ (positive K licenses)

end
end PrimitiveStanding.NumericalReceipt
