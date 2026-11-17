import PrimitiveStanding.CoherentBoundary
import PrimitiveStanding.IntrinsicProjectors
import PrimitiveStanding.TypedReceiver

/-! One count-open matrix packet of Section 4, not yet the upstream
licensing/use-level P0 receipt. Every response below is a computed matrix
of the same construction. The exact uniform-receiver contract and source
pp.14-18 were consulted before assembly. -/
namespace PrimitiveStanding.SharedMatrixPacket
open Matrix TypedReceiver
open scoped MatrixOrder ComplexOrder
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
noncomputable section

def upDiagonal (i : I) : ℝ := (NeutralResponse.baseDiagonal i)^2
def chargedDiagonal (i : I) : ℝ := (2 * NeutralResponse.baseDiagonal i - 1)^2

omit [DecidableEq I] in
theorem upDiagonal_positive (i : I) : 0 < upDiagonal i :=
  sq_pos_of_pos (NeutralResponse.baseDiagonal_positive i)

omit [DecidableEq I] in
theorem chargedDiagonal_positive (i : I) : 0 < chargedDiagonal i := by
  apply sq_pos_of_pos
  have h : (1 : ℝ) ≤ NeutralResponse.baseDiagonal i := by
    unfold NeutralResponse.baseDiagonal
    have h : (0 : ℝ) ≤ (Fintype.equivFin I i).val := by positivity
    linarith
  linarith

omit [DecidableEq I] in
theorem upDiagonal_injective : Function.Injective (upDiagonal (I := I)) := by
  intro i j h
  apply NeutralResponse.baseDiagonal_injective
  have hi := NeutralResponse.baseDiagonal_positive i
  have hj := NeutralResponse.baseDiagonal_positive j
  change (NeutralResponse.baseDiagonal i)^2 = (NeutralResponse.baseDiagonal j)^2 at h
  nlinarith

omit [DecidableEq I] in
theorem chargedDiagonal_injective : Function.Injective (chargedDiagonal (I := I)) := by
  intro i j h
  apply NeutralResponse.baseDiagonal_injective
  have hi : (1 : ℝ) ≤ NeutralResponse.baseDiagonal i := by
    unfold NeutralResponse.baseDiagonal
    have h : (0 : ℝ) ≤ (Fintype.equivFin I i).val := by positivity
    linarith
  have hj : (1 : ℝ) ≤ NeutralResponse.baseDiagonal j := by
    unfold NeutralResponse.baseDiagonal
    have h : (0 : ℝ) ≤ (Fintype.equivFin I j).val := by positivity
    linarith
  change (2 * NeutralResponse.baseDiagonal i - 1)^2 =
    (2 * NeutralResponse.baseDiagonal j - 1)^2 at h
  nlinarith

def A : Matrix I I ℂ := Matrix.diagonal (fun i => (upDiagonal i : ℂ))
def C : Matrix I I ℂ := Matrix.diagonal (fun i => (chargedDiagonal i : ℂ))

theorem A_posDef : (A (I := I)).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast upDiagonal_positive i

theorem C_posDef : (C (I := I)).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact_mod_cast chargedDiagonal_positive i

theorem A_simple [Nonempty I] : SeparatedSpectrum.SimpleSpectrum (A (I := I)) :=
  SeparatedSpectrum.diagonal_simple upDiagonal upDiagonal_injective

theorem C_simple [Nonempty I] : SeparatedSpectrum.SimpleSpectrum (C (I := I)) :=
  SeparatedSpectrum.diagonal_simple chargedDiagonal chargedDiagonal_injective

def Yu : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ :=
  displayedMap .quarkLeft .upRight (CFC.sqrt A)

def Ye : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ :=
  displayedMap .leptonLeft .chargedRight (CFC.sqrt C)

theorem sqrt_response (M : Matrix I I ℂ) (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M).conjTranspose = M := by
  have hn := hM.posSemidef.nonneg
  change CFC.sqrt M * star (CFC.sqrt M) = M
  rw [(CFC.sqrt_nonneg M).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self M]

theorem Yu_response : Yu (I := I) * (Yu (I := I)).conjTranspose =
    displayedMap .quarkLeft .quarkLeft A := by
  rw [Yu,displayedMap_response,sqrt_response A A_posDef]

theorem Ye_response : Ye (I := I) * (Ye (I := I)).conjTranspose =
    displayedMap .leptonLeft .leptonLeft C := by
  rw [Ye,displayedMap_response,sqrt_response C C_posDef]

def quarkInventory := IntrinsicProjectors.Inventory (fun i : I => (upDiagonal i : ℂ))

def quarkInventoryEquiv : I ≃ quarkInventory (I := I) :=
  IntrinsicProjectors.inventoryEquiv _ (Complex.ofReal_injective.comp upDiagonal_injective)

/-- Independent, nominally typed lepton boundary operators. No quark-to-
lepton eigenline pairing map is part of this packet's inventory. -/
def leptonBoundary (i : Copy .leptonLeft I) :
    Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ :=
  UniformResponse.occurrence i

def leptonEvolution (t : ℝ) : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ :=
  CoherentBoundary.evolution (I := Copy .leptonLeft I) t

/-- A single matrix-level receipt for each phase. This theorem deliberately
does not assert the still separate upstream licensing and full P0 closure. -/
theorem uniform_matrix_receipt [Nonempty I] (q : PhaseQuotient I Phase) :
    ∃ c : Cochain I Phase, phaseClass c = q ∧
      (A (I := I)).PosDef ∧ (C (I := I)).PosDef ∧
      SeparatedSpectrum.SimpleSpectrum (A (I := I)) ∧
      SeparatedSpectrum.SimpleSpectrum (C (I := I)) ∧
      (UniformResponse.response c UniformResponse.chosenDiagonal).PosDef ∧
      SeparatedSpectrum.SimpleSpectrum (UniformResponse.response c UniformResponse.chosenDiagonal) ∧
      (∀ i j, i ≠ j → Matrix.trace (UniformResponse.occurrence i *
        UniformResponse.response c UniformResponse.chosenDiagonal * UniformResponse.occurrence j *
        UniformResponse.response c UniformResponse.chosenDiagonal) = 1) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 / (4 * (Fintype.card (Copy .leptonLeft I) : ℝ)^2) →
        ∀ i j : Copy .leptonLeft I, i ≠ j → 0 < (CoherentBoundary.readout t i j).re) := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := Phase)).range q
  exact ⟨c,hc,A_posDef,C_posDef,A_simple,C_simple,
    UniformResponse.chosen_response_posDef c,SeparatedSpectrum.chosen_response_simple c,
    fun i j h => UniformResponse.pair_trace c _ i j h,
    fun t ht hs i j hij => CoherentBoundary.readout_positive t ht hs hij⟩

end
end PrimitiveStanding.SharedMatrixPacket
