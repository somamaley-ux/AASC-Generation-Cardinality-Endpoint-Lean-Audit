import PrimitiveStanding.PhysicalSource
import PrimitiveStanding.YukawaPacket
import PrimitiveStanding.MatrixGeneration
import PrimitiveStanding.PhysicalQuotient
import PrimitiveStanding.MassDetails
import PrimitiveStanding.AttachmentMeaning

/-! A joint receipt of the displayed physical equations of Section 4.
The original SM role-formation licenses are received premises, not proved
by these equations. See the ledger for the separate licensing obligation.
Every predicate below has an actual mathematical interpretation; none is
a generation-count, rank-one or minimality field. -/
namespace PrimitiveStanding.JointReceiver
open Matrix TypedReceiver PhysicalSource GeneratedUses TensorWires
open scoped MatrixOrder ComplexOrder
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

def Charged (p : Point I) : Prop :=
  (SharedMatrixPacket.A (I := I)).PosDef ∧
  (SharedMatrixPacket.C (I := I)).PosDef ∧
  (UniformResponse.response p.edges UniformResponse.chosenDiagonal).PosDef ∧
  SeparatedSpectrum.SimpleSpectrum (SharedMatrixPacket.A (I := I)) ∧
  SeparatedSpectrum.SimpleSpectrum (SharedMatrixPacket.C (I := I)) ∧
  SeparatedSpectrum.SimpleSpectrum (UniformResponse.response p.edges UniformResponse.chosenDiagonal) ∧
  SharedMatrixPacket.Yu (I := I) * (SharedMatrixPacket.Yu (I := I)).conjTranspose =
    displayedMap .quarkLeft .quarkLeft SharedMatrixPacket.A ∧
  SharedMatrixPacket.Ye (I := I) * (SharedMatrixPacket.Ye (I := I)).conjTranspose =
    displayedMap .leptonLeft .leptonLeft SharedMatrixPacket.C ∧
  downYukawa p.edges UniformResponse.chosenDiagonal *
    (downYukawa p.edges UniformResponse.chosenDiagonal).conjTranspose =
      displayedMap .quarkLeft .quarkLeft
        (UniformResponse.response p.edges UniformResponse.chosenDiagonal) ∧
  MatrixTransport.InvertibleMap (HiggsBridge.mass p.v (SharedMatrixPacket.Yu (I := I))) ∧
  MatrixTransport.InvertibleMap (HiggsBridge.mass p.v
    (downYukawa p.edges UniformResponse.chosenDiagonal)) ∧
  MatrixTransport.InvertibleMap (HiggsBridge.mass p.v (SharedMatrixPacket.Ye (I := I)))

theorem charged (p : Point I) (hp : Admitted p) : Charged p := by
  refine ⟨SharedMatrixPacket.A_posDef,SharedMatrixPacket.C_posDef,
    UniformResponse.chosen_response_posDef p.edges,SharedMatrixPacket.A_simple,
    SharedMatrixPacket.C_simple,SeparatedSpectrum.chosen_response_simple p.edges,
    SharedMatrixPacket.Yu_response,SharedMatrixPacket.Ye_response,
    downYukawa_response _ _ UniformResponse.chosenDiagonal_admissible,?_,?_,?_⟩
  · exact HiggsBridge.mass_invertible p.v hp.1 .quarkLeft .upRight
      (CFC.sqrt (SharedMatrixPacket.A (I := I)))
      ((CFC.isUnit_sqrt_iff (SharedMatrixPacket.A (I := I))
        (SharedMatrixPacket.A_posDef (I := I)).posSemidef.nonneg).mpr
          (SharedMatrixPacket.A_posDef (I := I)).isUnit)
  · exact HiggsBridge.mass_invertible p.v hp.1 .quarkLeft .downRight
      (UniformResponse.yukawa p.edges UniformResponse.chosenDiagonal)
      (UniformResponse.yukawa_isUnit p.edges _ UniformResponse.chosenDiagonal_admissible)
  · exact HiggsBridge.mass_invertible p.v hp.1 .leptonLeft .chargedRight
      (CFC.sqrt (SharedMatrixPacket.C (I := I)))
      ((CFC.isUnit_sqrt_iff (SharedMatrixPacket.C (I := I))
        (SharedMatrixPacket.C_posDef (I := I)).posSemidef.nonneg).mpr
          (SharedMatrixPacket.C_posDef (I := I)).isUnit)

def Comparison (p : Point I) : Prop :=
  (∀ i j, i ≠ j → Matrix.trace (UniformResponse.occurrence i *
    UniformResponse.response p.edges UniformResponse.chosenDiagonal * UniformResponse.occurrence j *
    UniformResponse.response p.edges UniformResponse.chosenDiagonal) = 1) ∧
  (∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → Matrix.trace (UniformResponse.occurrence i *
    UniformResponse.response p.edges UniformResponse.chosenDiagonal * UniformResponse.occurrence j *
    UniformResponse.response p.edges UniformResponse.chosenDiagonal * UniformResponse.occurrence k *
    UniformResponse.response p.edges UniformResponse.chosenDiagonal) =
      UniformResponse.phaseExp (triangleReader i j k (phaseClass p.edges))) ∧
  Algebra.adjoin ℂ ({SharedMatrixPacket.A,
    UniformResponse.response p.edges UniformResponse.chosenDiagonal} : Set (Matrix I I ℂ)) = ⊤ ∧
  (PhysicalQuotient.WeakCP SharedMatrixPacket.upDiagonal UniformResponse.chosenDiagonal p.edges ↔
    ¬Live (phaseClass p.edges))

omit [Nonempty I] in
theorem comparison (p : Point I) : Comparison p := by
  refine ⟨UniformResponse.pair_trace _ _,?_,?_,?_⟩
  · intro i j k h
    rw [triangleReader_class]
    exact UniformResponse.triangle_trace _ _ h
  · apply MatrixGeneration.full_algebra _
      (Complex.ofReal_injective.comp SharedMatrixPacket.upDiagonal_injective)
    intro i j hij
    rw [UniformResponse.response_offdiagonal _ _ hij]
    have h : ‖UniformResponse.phaseExp (p.edges.val i j)‖ = 1 := by
      simp [UniformResponse.phaseExp]
    exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
  · exact PhysicalQuotient.weakCP_iff_not_live _ SharedMatrixPacket.upDiagonal_injective _ _

def Boundary (p : Point I) : Prop :=
  (∀ t : ℝ, ∀ i : L (I := I), ∑ j, CoherentBoundary.readout t i j = 1) ∧
  (∀ t : ℝ, ∀ i j : L (I := I), 0 ≤ (CoherentBoundary.readout t i j).re ∧
    (CoherentBoundary.readout t i j).im = 0) ∧
  (∀ t : ℝ, 0 < t → t ≤ 1/(4*(Fintype.card (L (I := I)) : ℝ)^2) →
    ∀ i j : L (I := I), i ≠ j → 0 < (CoherentBoundary.readout t i j).re) ∧
  (∀ ℓ E : ℝ, 0 < E →
    (CoherentBoundary.evolution (I := L (I := I))
      (CoherentBoundary.propagationTime p.mu ℓ E) : Matrix (L (I := I)) (L (I := I)) ℂ) =
      NormedSpace.exp ((-Complex.I*((ℓ/(2*E) : ℝ) : ℂ)) •
        ((NeutralResponse.mass (I := L (I := I)) p.mu).conjTranspose * NeutralResponse.mass p.mu)))

omit [Nonempty I] in
theorem boundary (p : Point I) : Boundary p :=
  ⟨BoundaryInstrument.probability_normalized,
    fun t i j => ⟨BoundaryInstrument.probability_nonnegative t i j,
      BoundaryInstrument.probability_real t i j⟩,
    CoherentBoundary.readout_positive,BoundaryInstrument.propagation_from_mass p.mu⟩

def Joint (p : Point I) : Prop :=
  Nonempty ((PhysicalSource.diagram (I := I)).Realization (PhysicalSource.values p)) ∧
  ∀ (U : ∀ s : ReceiverInventory.Port, Matrix.unitaryGroup (ReceiverInventory.Space I s) ℂ)
    {a b} (e : Use (ReceiverInventory.Generator I) a b),
    eval (ReceiverInventory.Space I)
      (transport (ReceiverInventory.Space I) U (PhysicalSource.inventory p)) e =
    (eval (ReceiverInventory.Space I) (PhysicalSource.inventory p) e).map
      (MatrixTransport.act (frame (ReceiverInventory.Space I) U a)
        (frame (ReceiverInventory.Space I) U b))

omit [Nonempty I] in
theorem joint (p : Point I) (hp : Admitted p) : Joint p :=
  ⟨⟨PhysicalSource.realize p hp⟩,ReceiverInventory.finite_use_receipt p.edges p.v p.mu⟩

def anomalyResidual (n : ℕ) : Fin 5 → ℚ :=
  ![2*n-n-n,
    n*(2*(1/6)*(1/2)-(2/3)*(1/2)+(1/3)*(1/2)),
    n*(3*(1/6)*(1/2)-(1/2)*(1/2)),
    n*(6*(1/6)^3-3*(2/3)^3+3*(1/3)^3-2*(1/2)^3+1),
    n*(1-2+1-1+1)]

theorem anomaly_zero (n : ℕ) : anomalyResidual n = 0 := by
  ext a
  fin_cases a <;> norm_num [anomalyResidual]
  ring

def Charge : Prop :=
  (∀ s : Sector, Fintype.card (Copy s I) = Fintype.card I) ∧
  (∀ s : Sector, (GaugeReceiver.sixY s : ℚ) = 6*Hypercharge s) ∧
  anomalyResidual (Fintype.card I) = 0 ∧ Even (4*Fintype.card I) ∧
  (∀ s g, GaugeReceiver.representation (I := I) s g ∈
    Matrix.unitaryGroup (CarrierIndex I s) ℂ) ∧
  (∀ s, GaugeReceiver.representation (I := I) s CentralKernel.central = 1) ∧
  HiggsBridge.action CentralKernel.central = 1

omit [Nonempty I] in
theorem charge : Charge (I := I) :=
  ⟨fun s => Fintype.card_congr (displayEquiv s I),GaugeReceiver.sixY_correct,
    anomaly_zero _,PacketAlgebra.weak_doublets_even _,GaugeReceiver.representation_unitary,
    CentralKernel.central_trivial,HiggsBridge.central_trivial⟩

def Bridge (p : Point I) : Prop :=
  HiggsBridge.vacuum p.v ≠ 0 ∧ HiggsBridge.potential p.ell p.v (HiggsBridge.vacuum p.v) = 0 ∧
  (∀ g h, HiggsBridge.potential p.ell p.v (GaugeContractions.higgsTransform g h) =
    HiggsBridge.potential p.ell p.v h) ∧
  (∀ h, 0 ≤ HiggsBridge.potential p.ell p.v h) ∧
  (NeutralResponse.mass (I := L (I := I)) p.mu).transpose = NeutralResponse.mass p.mu ∧
  (((p.v^2/2 : ℝ) : ℂ) • NeutralResponse.coefficient (I := L (I := I)) p.mu p.v) =
    NeutralResponse.mass p.mu ∧
  (∀ g h l, GaugeContractions.weinberg (NeutralResponse.coefficient (I := L (I := I)) p.mu p.v)
    (GaugeContractions.higgsTransform g h) (fun i => GaugeContractions.leptonTransform g (l i)) =
      GaugeContractions.weinberg (NeutralResponse.coefficient p.mu p.v) h l) ∧
  (∀ g h q u d l e,
    YukawaPacket.up (SharedMatrixPacket.Yu (I := I)) (GaugeContractions.higgsTransform g h)
      (fun i => YukawaContractions.quarkTransform g (q i))
      (fun i => YukawaContractions.chargedColour 4 g (u i)) = YukawaPacket.up SharedMatrixPacket.Yu h q u ∧
    YukawaPacket.down (downYukawa p.edges UniformResponse.chosenDiagonal)
      (GaugeContractions.higgsTransform g h) (fun i => YukawaContractions.quarkTransform g (q i))
      (fun i => YukawaContractions.chargedColour (-2) g (d i)) =
        YukawaPacket.down (downYukawa p.edges UniformResponse.chosenDiagonal) h q d ∧
    YukawaPacket.charged (SharedMatrixPacket.Ye (I := I)) (GaugeContractions.higgsTransform g h)
      (fun i => GaugeContractions.leptonTransform g (l i))
      (fun i => GaugeReceiver.character (-6) g * e i) = YukawaPacket.charged SharedMatrixPacket.Ye h l e)

omit [Nonempty I] in
theorem bridge (p : Point I) (hp : Admitted p) : Bridge p :=
  ⟨HiggsBridge.vacuum_nonzero p.v hp.1,HiggsBridge.vacuum_minimum p.ell p.v,
    HiggsBridge.potential_invariant p.ell p.v,HiggsBridge.potential_nonneg p.ell p.v hp.2.2.1,
    NeutralResponse.mass_symmetric p.mu,NeutralResponse.common_higgs_fixation p.mu p.v hp.1,
    GaugeContractions.weinberg_gauge_invariant _,fun g h q u d l e =>
      ⟨YukawaPacket.up_invariant _ g h q u,YukawaPacket.down_invariant _ g h q d,
        YukawaPacket.charged_invariant _ g h l e⟩⟩

def Equations (p : Point I) : Prop :=
  Charge (I := I) ∧ Bridge p ∧ Charged p ∧ Comparison p ∧ Boundary p ∧ Joint p ∧
    MassDetails.Details p.edges p.v p.mu ∧
    AttachmentMeaning.Meanings SharedMatrixPacket.Yu
      (downYukawa p.edges UniformResponse.chosenDiagonal) SharedMatrixPacket.Ye
      (NeutralResponse.coefficient p.mu p.v)

theorem all_equations (p : Point I) (hp : Admitted p) : Equations p :=
  ⟨charge,bridge p hp,charged p hp,comparison p,boundary p,joint p hp,
    MassDetails.details p.edges p.v p.mu hp.1 hp.2.1,AttachmentMeaning.all_meanings _ _ _ _⟩

theorem uniform_receipt (q : PhaseQuotient I Phase) :
    ∃ p : Point I, phaseClass p.edges = q ∧ Admitted p ∧ Equations p := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := Phase)).range q
  exact ⟨point c,hc,point_admitted c,all_equations (point c) (point_admitted c)⟩

end
end PrimitiveStanding.JointReceiver
