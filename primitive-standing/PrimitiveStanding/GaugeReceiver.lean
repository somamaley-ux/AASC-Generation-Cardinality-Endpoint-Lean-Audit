import PrimitiveStanding.PacketUses
import PrimitiveStanding.PacketAlgebra

/-! Count-open inherited SU(3) × SU(2) × U(1) representation matrices,
with integer charge 6Y. This constructs their action; it does not assert
upstream primitive carrier formation. Definition 2.1 and Section 4 were
checked against the Companion and exact SM-1/SM-3/SM-5 cited editions. -/
namespace PrimitiveStanding.GaugeReceiver
open Matrix TypedReceiver ComplexConjugate
open scoped Kronecker
universe u
noncomputable section

abbrev Gauge := Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  (Matrix.specialUnitaryGroup (Fin 2) ℂ × Multiplicative Phase)

def colour : Gauge →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun g := ⟨g.1.val,g.1.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def weak : Gauge →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨g.2.1.val,g.2.1.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def sixY : Sector → ℤ
  | .quarkLeft => 1
  | .upRight => 4
  | .downRight => -2
  | .leptonLeft => -3
  | .chargedRight => -6

theorem sixY_correct (s : Sector) : (sixY s : ℚ) = 6 * Hypercharge s := by
  cases s <;> norm_num [sixY,Hypercharge]

def character (k : ℤ) : Gauge →* ℂ where
  toFun g := UniformResponse.phaseExp (k • Multiplicative.toAdd g.2.2)
  map_one' := by simp [UniformResponse.phaseExp]
  map_mul' g h := by
    change UniformResponse.phaseExp (k • (Multiplicative.toAdd g.2.2 + Multiplicative.toAdd h.2.2)) = _
    rw [smul_add,UniformResponse.phaseExp_add]

theorem character_unit (k : ℤ) (g : Gauge) : character k g * conj (character k g) = 1 := by
  change UniformResponse.phaseExp _ * conj (UniformResponse.phaseExp _) = 1
  rw [← UniformResponse.phaseExp_neg,← UniformResponse.phaseExp_add,add_neg_cancel,
    UniformResponse.phaseExp_zero]

section HomConstruction
variable {H A B : Type*} [Monoid H] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def tensorHom (f : H →* Matrix.unitaryGroup A ℂ) (g : H →* Matrix.unitaryGroup B ℂ) :
    H →* Matrix.unitaryGroup (A × B) ℂ where
  toFun h := MatrixTransport.tensorFrame (f h) (g h)
  map_one' := by
    apply Subtype.ext
    change (f 1 : Matrix A A ℂ) ⊗ₖ (g 1 : Matrix B B ℂ) = 1
    rw [map_one,map_one]
    exact Matrix.one_kronecker_one
  map_mul' h k := by
    apply Subtype.ext
    change (f (h*k) : Matrix A A ℂ) ⊗ₖ (g (h*k) : Matrix B B ℂ) =
      ((f h : Matrix A A ℂ) ⊗ₖ (g h : Matrix B B ℂ)) *
        ((f k : Matrix A A ℂ) ⊗ₖ (g k : Matrix B B ℂ))
    rw [map_mul,map_mul]
    exact Matrix.mul_kronecker_mul _ _ _ _

end HomConstruction

def trivial (H A : Type*) [Monoid H] [Fintype A] [DecidableEq A] :
    H →* Matrix.unitaryGroup A ℂ := 1

variable {I : Type u} [Fintype I] [DecidableEq I]

instance carrierFintype (s : Sector) : Fintype (CarrierIndex I s) := by
  cases s <;> dsimp [CarrierIndex] <;> infer_instance

instance carrierDecidableEq (s : Sector) : DecidableEq (CarrierIndex I s) := by
  cases s <;> dsimp [CarrierIndex] <;> infer_instance

def nonabelian : (s : Sector) → Gauge →* Matrix.unitaryGroup (CarrierIndex I s) ℂ
  | .quarkLeft => tensorHom colour (tensorHom weak (trivial Gauge (Copy .quarkLeft I)))
  | .upRight => tensorHom colour (trivial Gauge (Copy .upRight I))
  | .downRight => tensorHom colour (trivial Gauge (Copy .downRight I))
  | .leptonLeft => tensorHom weak (trivial Gauge (Copy .leptonLeft I))
  | .chargedRight => trivial Gauge (Copy .chargedRight I)

def representation (s : Sector) : Gauge →* Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ where
  toFun g := character (sixY s) g • (nonabelian (I := I) s g : Matrix _ _ ℂ)
  map_one' := by simp
  map_mul' g h := by
    change character (sixY s) (g*h) •
      (nonabelian (I := I) s (g*h) : Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ) = _
    rw [map_mul,map_mul]
    simp only [Submonoid.coe_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm (character (sixY s) g) (character (sixY s) h)]

theorem representation_unitary (s : Sector) (g : Gauge) :
    representation (I := I) s g ∈ Matrix.unitaryGroup (CarrierIndex I s) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (character (sixY s) g •
      (nonabelian (I := I) s g : Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ)) *
    (character (sixY s) g •
      (nonabelian (I := I) s g : Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ)).conjTranspose = 1
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    MatrixTransport.mul_adjoint,Complex.star_def,character_unit,one_smul]

/-- The weak alternating pairing is computed on the two actual components. -/
def epsilon (h l : Fin 2 → ℂ) : ℂ := h 0 * l 1 - h 1 * l 0

theorem epsilon_transform (W : Matrix (Fin 2) (Fin 2) ℂ) (h l : Fin 2 → ℂ) :
    epsilon (W *ᵥ h) (W *ᵥ l) = W.det * epsilon h l := by
  norm_num [epsilon,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.det_fin_two]
  ring

theorem epsilon_weak_invariant (g : Gauge) (h l : Fin 2 → ℂ) :
    epsilon ((weak g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ h)
      ((weak g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ l) = epsilon h l := by
  rw [epsilon_transform]
  have hd : (weak g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := g.2.1.property.2
  rw [hd,one_mul]

end
end PrimitiveStanding.GaugeReceiver
