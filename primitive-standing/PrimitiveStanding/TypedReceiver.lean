import PrimitiveStanding.UniformResponse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Nominally separate sector spaces and actual left/right Yukawa actions.
Source: Definition 2.1, pp.5–7, and shared packet pp.14–18. The exact
Companion duty contract and source inventory were consulted first. -/
namespace PrimitiveStanding.TypedReceiver
open Matrix
universe u

inductive Sector where
  | quarkLeft | upRight | downRight | leptonLeft | chargedRight
  deriving DecidableEq, Fintype

/-- Equal multiplicity does not make different sectors' occurrences the
same typed objects. Any coordinate identification is an explicit map. -/
inductive Copy (s : Sector) (I : Type u) where
  | position (i : I)
  deriving DecidableEq

def displayEquiv (s : Sector) (I : Type u) : Copy s I ≃ I where
  toFun | .position i => i
  invFun := .position
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance (s : Sector) (I : Type u) [Fintype I] : Fintype (Copy s I) :=
  Fintype.ofEquiv I (displayEquiv s I).symm

/-- The actual representation carrier indices: colour and weak indices
are distinct factors, with one common multiplicity copy per doublet. -/
def CarrierIndex (I : Type u) : Sector → Type u
  | .quarkLeft => Fin 3 × Fin 2 × Copy .quarkLeft I
  | .upRight => Fin 3 × Copy .upRight I
  | .downRight => Fin 3 × Copy .downRight I
  | .leptonLeft => Fin 2 × Copy .leptonLeft I
  | .chargedRight => Copy .chargedRight I

def Hypercharge : Sector → ℚ
  | .quarkLeft => 1/6
  | .upRight => 2/3
  | .downRight => -1/3
  | .leptonLeft => -1/2
  | .chargedRight => -1

def HiggsIndex := Fin 2
def higgsHypercharge : ℚ := 1/2

def displayedMap {I : Type u} (target source : Sector) (M : Matrix I I ℂ) :
    Matrix (Copy target I) (Copy source I) ℂ :=
  M.submatrix (displayEquiv target I) (displayEquiv source I)

theorem displayedMap_response {I : Type u} [Fintype I] (s t : Sector) (Y : Matrix I I ℂ) :
    displayedMap s t Y * (displayedMap s t Y).conjTranspose =
      displayedMap s s (Y * Y.conjTranspose) := by
  unfold displayedMap
  rw [Matrix.conjTranspose_submatrix]
  exact Matrix.submatrix_mul_equiv _ _ _ (displayEquiv t I) _

noncomputable def downYukawa {I : Type u} [Fintype I] [DecidableEq I]
    (c : Cochain I Phase) (d : I → ℝ) :
    Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ :=
  displayedMap .quarkLeft .downRight (UniformResponse.yukawa c d)

theorem downYukawa_response {I : Type u} [Fintype I] [DecidableEq I]
    (c : Cochain I Phase) (d : I → ℝ)
    (hd : ∀ i, ((Fintype.card I - 1 : ℕ) : ℝ) < d i) :
    downYukawa c d * (downYukawa c d).conjTranspose =
      displayedMap .quarkLeft .quarkLeft (UniformResponse.response c d) := by
  rw [downYukawa,displayedMap_response,UniformResponse.yukawa_response c d hd]

/-- Rectangular Yukawa maps transform by their independent target/source
unitaries. Their charged response transforms on the target alone. -/
theorem left_right_response {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (U : Matrix.unitaryGroup R ℂ)
    (V : Matrix.unitaryGroup S ℂ) (Y : Matrix R S ℂ) :
    ((U : Matrix R R ℂ) * Y * (V : Matrix S S ℂ).conjTranspose) *
      ((U : Matrix R R ℂ) * Y * (V : Matrix S S ℂ).conjTranspose).conjTranspose =
      (U : Matrix R R ℂ) * (Y * Y.conjTranspose) * (U : Matrix R R ℂ).conjTranspose := by
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hv : (V : Matrix S S ℂ).conjTranspose * V = 1 := Unitary.coe_star_mul_self V
  simp only [←Matrix.mul_assoc (V : Matrix S S ℂ).conjTranspose (V : Matrix S S ℂ),hv,
    Matrix.one_mul]

end PrimitiveStanding.TypedReceiver
