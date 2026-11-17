import PrimitiveStanding.CentralKernel

/-! The actual invariant colour/weak pairings and the law-only Weinberg
contraction on the inherited L,H fields, Section 4 pp.14-17. The same
fixed gauge element and scalar parameter act on every tensor factor. -/
namespace PrimitiveStanding.GaugeContractions
open Matrix GaugeReceiver ComplexConjugate
noncomputable section

def pairing {A : Type*} [Fintype A] (x y : A → ℂ) : ℂ := star x ⬝ᵥ y

theorem pairing_unitary {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (x y : A → ℂ) :
    pairing ((U : Matrix A A ℂ) *ᵥ x) ((U : Matrix A A ℂ) *ᵥ y) = pairing x y := by
  unfold pairing
  rw [Matrix.star_mulVec,dotProduct_mulVec,Matrix.vecMul_vecMul,
    MatrixTransport.adjoint_mul,Matrix.vecMul_one]

theorem epsilon_smul (a b : ℂ) (h l : Fin 2 → ℂ) :
    epsilon (a • h) (b • l) = (a*b) * epsilon h l := by
  simp only [epsilon,Pi.smul_apply,smul_eq_mul]
  ring

def higgsTransform (g : Gauge) (h : Fin 2 → ℂ) : Fin 2 → ℂ :=
  character 3 g • ((weak g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ h)

def leptonTransform (g : Gauge) (l : Fin 2 → ℂ) : Fin 2 → ℂ :=
  character (-3) g • ((weak g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ l)

theorem opposite_characters (k : ℤ) (g : Gauge) : character k g * character (-k) g = 1 := by
  change UniformResponse.phaseExp (k • _) * UniformResponse.phaseExp ((-k) • _) = 1
  rw [neg_smul,← UniformResponse.phaseExp_add,add_neg_cancel,UniformResponse.phaseExp_zero]

theorem lepton_higgs_invariant (g : Gauge) (h l : Fin 2 → ℂ) :
    epsilon (higgsTransform g h) (leptonTransform g l) = epsilon h l := by
  rw [higgsTransform,leptonTransform,epsilon_smul,opposite_characters,
    one_mul,epsilon_weak_invariant]

def weinberg {A : Type*} [Fintype A] (κ : Matrix A A ℂ)
    (h : Fin 2 → ℂ) (l : A → Fin 2 → ℂ) : ℂ :=
  ∑ a, ∑ b, κ a b * epsilon h (l a) * epsilon h (l b)

theorem weinberg_gauge_invariant {A : Type*} [Fintype A]
    (κ : Matrix A A ℂ) (g : Gauge) (h : Fin 2 → ℂ) (l : A → Fin 2 → ℂ) :
    weinberg κ (higgsTransform g h) (fun a => leptonTransform g (l a)) = weinberg κ h l := by
  unfold weinberg
  simp only [lepton_higgs_invariant]

end
end PrimitiveStanding.GaugeContractions
