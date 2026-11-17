import PrimitiveStanding.GaugeContractions

/-! Actual charged bridge contractions of Section 4, PDF pp.14-15.
Def.2.1's Companion contract, the exact charged-contraction equations,
SM-3 Def.5.9, SM-5 Sections 5-6/11 and the read-only AASC interfaces were
consulted. No generation number or numerical mass selects these maps. -/
namespace PrimitiveStanding.YukawaContractions
open Matrix GaugeReceiver GaugeContractions ComplexConjugate
noncomputable section

theorem character_add (k l : ℤ) (g : Gauge) :
    character (k+l) g = character k g * character l g := by
  change UniformResponse.phaseExp ((k+l) • _) = _
  rw [add_smul,UniformResponse.phaseExp_add]
  rfl

theorem character_neg (k : ℤ) (g : Gauge) : character (-k) g = conj (character k g) := by
  change UniformResponse.phaseExp ((-k) • _) = _
  rw [neg_smul,UniformResponse.phaseExp_neg]
  rfl

theorem pairing_smul {A : Type*} [Fintype A] (a b : ℂ) (x y : A → ℂ) :
    pairing (a • x) (b • y) = (conj a*b) * pairing x y := by
  simp only [pairing,dotProduct,Pi.star_apply,Pi.smul_apply,smul_eq_mul,
    Complex.star_def,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pairing_sum_right {A B : Type*} [Fintype A] [Fintype B]
    (h : A → ℂ) (w : B → ℂ) (q : B → A → ℂ) :
    pairing h (∑ b, w b • q b) = ∑ b, w b * pairing h (q b) := by
  simp only [pairing,dotProduct,Finset.sum_apply,Pi.star_apply,Pi.smul_apply,
    smul_eq_mul,Complex.star_def,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem epsilon_sum_right {A : Type*} [Fintype A]
    (h : Fin 2 → ℂ) (w : A → ℂ) (q : A → Fin 2 → ℂ) :
    epsilon h (∑ a, w a • q a) = ∑ a, w a * epsilon h (q a) := by
  simp only [epsilon,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

def chargedColour (k : ℤ) (g : Gauge) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  character k g • ((colour g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x)

def quarkTransform (g : Gauge) (q : Fin 3 → Fin 2 → ℂ) : Fin 3 → Fin 2 → ℂ :=
  fun a => character 1 g • ∑ b, colour g a b • ((weak g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q b)

/-- The weak contractions have the actual right-singlet charge and colour
type: up is epsilon(H,Q), down is H*Q, and charged lepton is H*L. -/
def upProjection (h : Fin 2 → ℂ) (q : Fin 3 → Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun a => epsilon h (q a)

def downProjection (h : Fin 2 → ℂ) (q : Fin 3 → Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun a => pairing h (q a)

def leptonProjection (h l : Fin 2 → ℂ) : ℂ := pairing h l

theorem upProjection_covariant (g : Gauge) (h : Fin 2 → ℂ) (q : Fin 3 → Fin 2 → ℂ) :
    upProjection (higgsTransform g h) (quarkTransform g q) = chargedColour 4 g (upProjection h q) := by
  ext a
  change epsilon (character 3 g • _) (character 1 g • _) = _
  rw [epsilon_smul,epsilon_sum_right]
  simp only [epsilon_weak_invariant]
  have hc : character 3 g * character 1 g = character 4 g := (character_add 3 1 g).symm
  rw [hc]
  rfl

theorem downProjection_covariant (g : Gauge) (h : Fin 2 → ℂ) (q : Fin 3 → Fin 2 → ℂ) :
    downProjection (higgsTransform g h) (quarkTransform g q) = chargedColour (-2) g (downProjection h q) := by
  ext a
  change pairing (character 3 g • _) (character 1 g • _) = _
  rw [pairing_smul,pairing_sum_right]
  simp only [pairing_unitary]
  have hc : conj (character 3 g) * character 1 g = character (-2) g := by
    rw [← character_neg]
    exact (character_add (-3) 1 g).symm
  rw [hc]
  rfl

theorem leptonProjection_covariant (g : Gauge) (h l : Fin 2 → ℂ) :
    leptonProjection (higgsTransform g h) (leptonTransform g l) =
      character (-6) g * leptonProjection h l := by
  unfold leptonProjection higgsTransform leptonTransform
  rw [pairing_smul,pairing_unitary,← character_neg]
  have hc : character (-3) g * character (-3) g = character (-6) g :=
    (character_add (-3) (-3) g).symm
  rw [hc]

theorem charged_pairing_invariant (k : ℤ) (g : Gauge) (x y : Fin 3 → ℂ) :
    pairing (chargedColour k g x) (chargedColour k g y) = pairing x y := by
  unfold chargedColour
  rw [pairing_smul,pairing_unitary]
  have hc : conj (character k g) * character k g = 1 := by
    rw [mul_comm]; exact character_unit k g
  rw [hc,one_mul]

theorem up_contraction_invariant (g : Gauge) (h : Fin 2 → ℂ)
    (q : Fin 3 → Fin 2 → ℂ) (u : Fin 3 → ℂ) :
    pairing (upProjection (higgsTransform g h) (quarkTransform g q)) (chargedColour 4 g u) =
      pairing (upProjection h q) u := by
  rw [upProjection_covariant,charged_pairing_invariant]

theorem down_contraction_invariant (g : Gauge) (h : Fin 2 → ℂ)
    (q : Fin 3 → Fin 2 → ℂ) (d : Fin 3 → ℂ) :
    pairing (downProjection (higgsTransform g h) (quarkTransform g q)) (chargedColour (-2) g d) =
      pairing (downProjection h q) d := by
  rw [downProjection_covariant,charged_pairing_invariant]

theorem lepton_contraction_invariant (g : Gauge) (h l : Fin 2 → ℂ) (e : ℂ) :
    conj (leptonProjection (higgsTransform g h) (leptonTransform g l)) * (character (-6) g * e) =
      conj (leptonProjection h l) * e := by
  rw [leptonProjection_covariant,map_mul]
  have hc := character_unit (-6) g
  calc
    _ = (character (-6) g * conj (character (-6) g)) * (conj (leptonProjection h l) * e) := by ring
    _ = _ := by rw [hc,one_mul]

end
end PrimitiveStanding.YukawaContractions
