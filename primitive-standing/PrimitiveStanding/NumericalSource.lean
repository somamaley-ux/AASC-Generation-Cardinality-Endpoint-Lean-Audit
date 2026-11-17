import PrimitiveStanding.NumericalMass
import PrimitiveStanding.NumericalCharged
import PrimitiveStanding.ReceiverQuestions

/-! One common source/cone and actual finite-use inventory for the exact
Prop.4.4 numerical packet. The existing physical diagram's actual maps
are reused; its old uniform-family VALUES are not reused. All required
charged, EFT, mass, response, exponential, domain and history overlaps are
proved for these numerical values. Source contract and read-only AASC
RoleOccupancyGeneration were inspected before construction. -/
namespace PrimitiveStanding.NumericalSource
open Matrix TypedReceiver TensorWires GeneratedUses SourceCone ReceiverInventory
noncomputable section

structure Parameters where
  v : ℝ
  mu : ℝ
  ell : ℝ
  gaugeCoupling : Fin 3 → ℝ

def Admitted (p : Parameters) : Prop :=
  0 < p.v ∧ 0 < p.mu ∧ 0 < p.ell ∧ ∀ i, 0 < p.gaugeCoupling i

def point : Parameters := ⟨1,1,1,fun _ => 1⟩
theorem point_admitted : Admitted point := by norm_num [Admitted,point]

abbrev L := Copy .leptonLeft (Fin 3)
abbrev M := Matrix L L ℂ

def neutral (p : Parameters) : M :=
  displayedMap .leptonLeft .leptonLeft (NumericalMass.coefficient p.mu p.v)
def mass (p : Parameters) : M := displayedMap .leptonLeft .leptonLeft (NumericalMass.mass p.mu)
def response : M := displayedMap .leptonLeft .leptonLeft NumericalBoundary.N
def kernel (t : ℝ) : M := displayedMap .leptonLeft .leptonLeft
  (NumericalBoundary.evolution t : Matrix (Fin 3) (Fin 3) ℂ)
def readout (t : ℝ) (i j : L) : ℂ := Matrix.trace
  (UniformResponse.occurrence j * kernel t * UniformResponse.occurrence i * (kernel t).conjTranspose)

open scoped Matrix.Norms.Operator in
theorem displayed_exp (A : Matrix (Fin 3) (Fin 3) ℂ) :
    displayedMap .leptonLeft .leptonLeft (NormedSpace.exp A) =
      NormedSpace.exp (displayedMap .leptonLeft .leptonLeft A) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (displayEquiv .leptonLeft (Fin 3)).symm
  exact NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional A

theorem kernel_exp (t : ℝ) : kernel t = NormedSpace.exp ((-Complex.I*t) • response) := by
  rw [kernel,NumericalBoundary.evolution_eq_exp,displayed_exp]
  rfl

theorem mass_gram (p : Parameters) : (mass p).conjTranspose * mass p = (p.mu^2 : ℂ) • response := by
  have ha : (mass p).conjTranspose =
      displayedMap .leptonLeft .leptonLeft (NumericalMass.mass p.mu).conjTranspose := by
    unfold mass displayedMap
    rw [Matrix.conjTranspose_submatrix]
  rw [ha,mass,HiggsBridge.displayedMap_mul,NumericalMass.mass_response]
  rfl

theorem common_higgs (p : Parameters) (hp : Admitted p) :
    (((p.v^2/2 : ℝ) : ℂ) • neutral p) = mass p :=
  congrArg (displayedMap .leptonLeft .leptonLeft) (NumericalMass.common_higgs p.mu p.v hp.1)

def inventory (p : Parameters) : Interpretation (Space (Fin 3)) (Generator (Fin 3)) := by
  intro a b g
  cases g with
  | up => exact some NumericalCharged.Yu
  | down => exact some NumericalCharged.Yd
  | charged => exact some NumericalCharged.Ye
  | neutral => exact if 0 < p.v ∧ 0 < p.mu then some (neutral p) else none
  | propagation l E => exact (if 0 < E ∧ 0 < p.mu then
      some (kernel (CoherentBoundary.propagationTime p.mu l E)) else none)
  | upAttachment => exact some (FullAttachments.up NumericalCharged.Yu)
  | downAttachment => exact some (FullAttachments.down NumericalCharged.Yd)
  | chargedAttachment => exact some (FullAttachments.charged NumericalCharged.Ye)
  | weinbergAttachment => exact (if 0 < p.v ∧ 0 < p.mu then
      some (FullAttachments.weinberg (neutral p)) else none)
  | gauge s g => exact interpret NumericalCharged.edges p.v p.mu (.gauge s g)
  | higgsGauge g => exact interpret NumericalCharged.edges p.v p.mu (.higgsGauge g)
  | quarkProjector i => exact interpret NumericalCharged.edges p.v p.mu (.quarkProjector i)
  | leptonProjector i => exact interpret NumericalCharged.edges p.v p.mu (.leptonProjector i)
  | higgsFixation => exact interpret NumericalCharged.edges p.v p.mu .higgsFixation
  | weakPairing => exact interpret NumericalCharged.edges p.v p.mu .weakPairing

def values (p : Parameters) : (PhysicalSource.diagram (I := Fin 3)).Values
  | .higgs => ⟨(p.v,p.ell)⟩
  | .charged => (some NumericalCharged.Yu,some NumericalCharged.Yd,some NumericalCharged.Ye)
  | .chargedAttachments => (some (FullAttachments.up NumericalCharged.Yu),
      some (FullAttachments.down NumericalCharged.Yd),some (FullAttachments.charged NumericalCharged.Ye))
  | .weinbergAttachment => some (FullAttachments.weinberg (neutral p))
  | .eft => (p.v,some (neutral p))
  | .mass => some (mass p)
  | .response => (p.mu,response)
  | .gram => some ((p.mu^2 : ℂ) • response)
  | .flow => (p.mu,kernel)
  | .boundary => readout
  | .protocol l E => if 0 < E ∧ 0 < p.mu then
      some (kernel (CoherentBoundary.propagationTime p.mu l E)) else none
  | .fixation => ⟨p.v⟩
  | .generators => (p.v,inventory p)
  | .failures => fun _ _ e => (eval _ (inventory p) e).isNone
  | .histories => fun _ _ e => record _ (inventory p) e

theorem compatible (p : Parameters) (hp : Admitted p) :
    (PhysicalSource.diagram (I := Fin 3)).Compatible (values p) := by
  intro a b e
  cases e with
  | higgs_fixation => rfl
  | eft_fixation => rfl
  | generators_eft =>
    change (p.v,if 0 < p.v ∧ 0 < p.mu then some (neutral p) else none) = (p.v,some (neutral p))
    rw [if_pos ⟨hp.1,hp.2.1⟩]
  | generators_charged => rfl
  | charged_attachments => rfl
  | generators_attachments => rfl
  | eft_attachment => rfl
  | generators_weinberg =>
    change (if 0 < p.v ∧ 0 < p.mu then some (FullAttachments.weinberg (neutral p)) else none) = _
    exact if_pos ⟨hp.1,hp.2.1⟩
  | eft_mass =>
    change some ((((p.v^2/2 : ℝ) : ℂ) • neutral p)) = _
    rw [common_higgs p hp]
    rfl
  | mass_gram =>
    change some ((mass p).conjTranspose * mass p) = _
    rw [mass_gram]
    rfl
  | response_gram => rfl
  | response_flow =>
    change (p.mu,fun t : ℝ => NormedSpace.exp ((-Complex.I*(t : ℂ)) • response)) = (p.mu,kernel)
    apply Prod.ext
    · rfl
    · funext t; exact (kernel_exp t).symm
  | flow_boundary => rfl
  | flow_protocol _ _ => rfl
  | generators_protocol _ _ => rfl
  | generators_failures => rfl
  | generators_histories => rfl

def cone : (PhysicalSource.diagram (I := Fin 3)).Cone {p : Parameters // Admitted p} where
  projection a p := values p.val a
  commute e p := compatible p.val p.property e

def realize (p : Parameters) (hp : Admitted p) :
    (PhysicalSource.diagram (I := Fin 3)).Realization (values p) where
  Source := {p : Parameters // Admitted p}
  point := ⟨p,hp⟩
  cone := cone
  recover _ := rfl

theorem finite_use (p : Parameters)
    (U : ∀ s : Port, Matrix.unitaryGroup (Space (Fin 3) s) ℂ) {a b}
    (e : Use (Generator (Fin 3)) a b) :
    eval (Space (Fin 3)) (transport (Space (Fin 3)) U (inventory p)) e =
      (eval (Space (Fin 3)) (inventory p) e).map
        (MatrixTransport.act (frame (Space (Fin 3)) U a) (frame (Space (Fin 3)) U b)) :=
  eval_transport (Space (Fin 3)) U (inventory p) e

end
end PrimitiveStanding.NumericalSource
