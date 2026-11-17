import PrimitiveStanding.YukawaContractions

/-! Charged contractions with all anonymous multiplicity indices retained.
These use the nominal source/target types of the actual Yukawa maps and
one gauge transformation for every participating field. Section 4's
three hypercharge contractions and Def.2.1 were consulted before assembly. -/
namespace PrimitiveStanding.YukawaPacket
open Matrix TypedReceiver GaugeReceiver GaugeContractions YukawaContractions ComplexConjugate
open scoped Kronecker
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def up (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ) (h : Fin 2 → ℂ)
    (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ) (u : Copy .upRight I → Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, Y i j * pairing (upProjection h (q i)) (u j)

def down (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ) (h : Fin 2 → ℂ)
    (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ) (d : Copy .downRight I → Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, Y i j * pairing (downProjection h (q i)) (d j)

def charged (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ) (h : Fin 2 → ℂ)
    (l : Copy .leptonLeft I → Fin 2 → ℂ) (e : Copy .chargedRight I → ℂ) : ℂ :=
  ∑ i, ∑ j, Y i j * conj (leptonProjection h (l i)) * e j

omit [DecidableEq I] in
theorem up_invariant (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (u : Copy .upRight I → Fin 3 → ℂ) :
    up Y (higgsTransform g h) (fun i => quarkTransform g (q i)) (fun j => chargedColour 4 g (u j)) =
      up Y h q u := by
  simp only [up,up_contraction_invariant]

omit [DecidableEq I] in
theorem down_invariant (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (d : Copy .downRight I → Fin 3 → ℂ) :
    down Y (higgsTransform g h) (fun i => quarkTransform g (q i)) (fun j => chargedColour (-2) g (d j)) =
      down Y h q d := by
  simp only [down,down_contraction_invariant]

omit [DecidableEq I] in
theorem charged_invariant (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) (e : Copy .chargedRight I → ℂ) :
    charged Y (higgsTransform g h) (fun i => leptonTransform g (l i))
      (fun j => character (-6) g * e j) = charged Y h l e := by
  unfold charged
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc (Y i j),lepton_contraction_invariant,← mul_assoc]

def quarkCarrier (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ) : CarrierIndex I .quarkLeft → ℂ :=
  fun p => q p.2.2 p.1 p.2.1

/-- The component transformation used in the contraction proof is exactly
the action of the constructed carrier representation, not a replacement
action fitted separately to the invariance calculation. -/
theorem quarkCarrier_action (g : Gauge) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ) :
    quarkCarrier (fun i => quarkTransform g (q i)) =
      representation .quarkLeft g *ᵥ quarkCarrier q := by
  ext ⟨a,b,i⟩
  change _ = (((character 1 g) •
    ((colour g : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
      ((weak g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (1 : Matrix (Copy .quarkLeft I) (Copy .quarkLeft I) ℂ)))) *ᵥ quarkCarrier q) (a,b,i)
  simp only [quarkCarrier,quarkTransform,Matrix.mulVec,Matrix.smul_apply,dotProduct,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]

def singletCarrier (s : Sector) (q : Copy s I → Fin 3 → ℂ) :
    Fin 3 × Copy s I → ℂ := fun p => q p.2 p.1

theorem upCarrier_action (g : Gauge) (q : Copy .upRight I → Fin 3 → ℂ) :
    singletCarrier .upRight (fun i => chargedColour 4 g (q i)) =
      representation .upRight g *ᵥ singletCarrier .upRight q := by
  ext ⟨a,i⟩
  change _ = (((character 4 g) •
    ((colour g : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
      (1 : Matrix (Copy .upRight I) (Copy .upRight I) ℂ))) *ᵥ _) (a,i)
  simp only [singletCarrier,chargedColour,Matrix.mulVec,Matrix.smul_apply,dotProduct,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,Pi.smul_apply,
    smul_eq_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]

theorem downCarrier_action (g : Gauge) (q : Copy .downRight I → Fin 3 → ℂ) :
    singletCarrier .downRight (fun i => chargedColour (-2) g (q i)) =
      representation .downRight g *ᵥ singletCarrier .downRight q := by
  ext ⟨a,i⟩
  change _ = (((character (-2) g) •
    ((colour g : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ
      (1 : Matrix (Copy .downRight I) (Copy .downRight I) ℂ))) *ᵥ _) (a,i)
  simp only [singletCarrier,chargedColour,Matrix.mulVec,Matrix.smul_apply,dotProduct,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,Pi.smul_apply,
    smul_eq_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]

def leptonCarrier (q : Copy .leptonLeft I → Fin 2 → ℂ) : CarrierIndex I .leptonLeft → ℂ :=
  fun p => q p.2 p.1

theorem leptonCarrier_action (g : Gauge) (q : Copy .leptonLeft I → Fin 2 → ℂ) :
    leptonCarrier (fun i => leptonTransform g (q i)) =
      representation .leptonLeft g *ᵥ leptonCarrier q := by
  ext ⟨a,i⟩
  change _ = (((character (-3) g) •
    ((weak g : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
      (1 : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ))) *ᵥ _) (a,i)
  simp only [leptonCarrier,leptonTransform,Matrix.mulVec,Matrix.smul_apply,dotProduct,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,Pi.smul_apply,
    smul_eq_mul,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]

theorem chargedCarrier_action (g : Gauge) (q : Copy .chargedRight I → ℂ) :
    (fun i => character (-6) g * q i) = representation .chargedRight g *ᵥ q := by
  change _ = ((character (-6) g • (1 : Matrix (Copy .chargedRight I) (Copy .chargedRight I) ℂ)) *ᵥ q)
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

end
end PrimitiveStanding.YukawaPacket
