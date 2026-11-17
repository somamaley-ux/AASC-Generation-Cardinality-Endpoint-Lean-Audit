import PrimitiveStanding.GaugeReceiver

/-! The usual central Z6 generator acts trivially in the received matter
representations, uniformly in occurrence multiplicity; Section 4, p.15.
This is a global charge check, not a numerical generation selector. -/
namespace PrimitiveStanding.CentralKernel
open Matrix TypedReceiver GaugeReceiver
open scoped Kronecker
noncomputable section

def scalarSU (n : ℕ) (φ : Phase) (h : n • φ = 0) : Matrix.specialUnitaryGroup (Fin n) ℂ := by
  let U := CoherentBoundary.phaseDiagonal (fun _ : Fin n => AddCircle.toCircle φ)
  refine ⟨U.val,U.property,?_⟩
  change (Matrix.diagonal (fun _ : Fin n => UniformResponse.phaseExp φ)).det = 1
  rw [Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hp : UniformResponse.phaseExp (n • φ) = UniformResponse.phaseExp φ ^ n := by
    simp only [UniformResponse.phaseExp,AddCircle.toCircle_nsmul,Circle.coe_pow]
  rw [← hp,h,UniformResponse.phaseExp_zero]

def third : Phase := ((1/3 : ℝ) : Phase)
def half : Phase := ((1/2 : ℝ) : Phase)
def sixth : Phase := ((1/6 : ℝ) : Phase)

theorem third_order : 3 • third = 0 := by
  rw [third,← AddCircle.coe_nsmul]
  norm_num [nsmul_eq_mul,AddCircle.coe_period]

theorem half_order : 2 • half = 0 := by
  rw [half,← AddCircle.coe_nsmul]
  norm_num [nsmul_eq_mul,AddCircle.coe_period]

def central : Gauge := (scalarSU 3 third third_order,
  scalarSU 2 half half_order,Multiplicative.ofAdd sixth)

def colourPhase : Sector → Phase
  | .quarkLeft | .upRight | .downRight => third
  | .leptonLeft | .chargedRight => 0

def weakPhase : Sector → Phase
  | .quarkLeft | .leptonLeft => half
  | .upRight | .downRight | .chargedRight => 0

theorem charge_cancellation (s : Sector) :
    sixY s • sixth + colourPhase s + weakPhase s = 0 := by
  have hz (k : ℤ) : k • sixth = (((k : ℝ) * (1/6) : ℝ) : Phase) := by
    rw [sixth,← AddCircle.coe_zsmul]
    simp only [zsmul_eq_mul]
  rw [hz]
  cases s with
  | quarkLeft =>
    norm_num only [sixY,Int.cast_ofNat,colourPhase,weakPhase,third,half]
    rw [← AddCircle.coe_add,← AddCircle.coe_add]
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
    exact ⟨1,by norm_num⟩
  | upRight =>
    norm_num only [sixY,Int.cast_ofNat,colourPhase,weakPhase,third,half]
    rw [add_zero,← AddCircle.coe_add]
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
    exact ⟨1,by norm_num⟩
  | downRight =>
    norm_num only [sixY,Int.cast_ofNat,Int.cast_neg,colourPhase,weakPhase,third,half]
    rw [add_zero,← AddCircle.coe_add]
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
    exact ⟨0,by norm_num⟩
  | leptonLeft =>
    norm_num only [sixY,Int.cast_ofNat,Int.cast_neg,colourPhase,weakPhase,third,half]
    rw [add_zero,← AddCircle.coe_add]
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
    exact ⟨0,by norm_num⟩
  | chargedRight =>
    norm_num only [sixY,Int.cast_ofNat,Int.cast_neg,colourPhase,weakPhase,third,half]
    rw [add_zero,add_zero]
    apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
    exact ⟨-1,by norm_num⟩

theorem scalar_kronecker {A B : Type*} [DecidableEq A] [DecidableEq B] (z w : ℂ) :
    (Matrix.diagonal (fun _ : A => z)) ⊗ₖ (Matrix.diagonal (fun _ : B => w)) =
      Matrix.diagonal (fun _ : A × B => z*w) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [Matrix.kroneckerMap_apply,Matrix.diagonal,hi,hj,Prod.mk.injEq]

theorem scalar_diagonal {A : Type*} [DecidableEq A] (z : ℂ) :
    Matrix.diagonal (fun _ : A => z) = z • (1 : Matrix A A ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal,Matrix.smul_apply,h]

universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem nonabelian_central (s : Sector) :
    (nonabelian (I := I) s central : Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ) =
      UniformResponse.phaseExp (colourPhase s + weakPhase s) • 1 := by
  cases s with
  | quarkLeft =>
    change Matrix.diagonal (fun _ : Fin 3 => UniformResponse.phaseExp third) ⊗ₖ
      (Matrix.diagonal (fun _ : Fin 2 => UniformResponse.phaseExp half) ⊗ₖ
        (1 : Matrix (Copy .quarkLeft I) (Copy .quarkLeft I) ℂ)) = _
    rw [← Matrix.diagonal_one,scalar_kronecker,scalar_kronecker]
    simpa only [mul_one,UniformResponse.phaseExp_add] using
      (scalar_diagonal (A := CarrierIndex I .quarkLeft)
        (UniformResponse.phaseExp third * UniformResponse.phaseExp half))
  | upRight =>
    change Matrix.diagonal (fun _ : Fin 3 => UniformResponse.phaseExp third) ⊗ₖ
      (1 : Matrix (Copy .upRight I) (Copy .upRight I) ℂ) = _
    rw [← Matrix.diagonal_one,scalar_kronecker]
    simpa only [mul_one,colourPhase,weakPhase,add_zero] using
      (scalar_diagonal (A := CarrierIndex I .upRight) (UniformResponse.phaseExp third))
  | downRight =>
    change Matrix.diagonal (fun _ : Fin 3 => UniformResponse.phaseExp third) ⊗ₖ
      (1 : Matrix (Copy .downRight I) (Copy .downRight I) ℂ) = _
    rw [← Matrix.diagonal_one,scalar_kronecker]
    simpa only [mul_one,colourPhase,weakPhase,add_zero] using
      (scalar_diagonal (A := CarrierIndex I .downRight) (UniformResponse.phaseExp third))
  | leptonLeft =>
    change Matrix.diagonal (fun _ : Fin 2 => UniformResponse.phaseExp half) ⊗ₖ
      (1 : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) = _
    rw [← Matrix.diagonal_one,scalar_kronecker]
    simpa only [mul_one,colourPhase,weakPhase,zero_add] using
      (scalar_diagonal (A := CarrierIndex I .leptonLeft) (UniformResponse.phaseExp half))
  | chargedRight =>
    change (1 : Matrix (Copy .chargedRight I) (Copy .chargedRight I) ℂ) = _
    simp [colourPhase,weakPhase]

theorem central_trivial (s : Sector) : representation (I := I) s central = 1 := by
  change character (sixY s) central •
    (nonabelian (I := I) s central : Matrix (CarrierIndex I s) (CarrierIndex I s) ℂ) = 1
  rw [nonabelian_central,smul_smul]
  change (UniformResponse.phaseExp (sixY s • sixth) *
    UniformResponse.phaseExp (colourPhase s + weakPhase s)) • (1 : Matrix _ _ ℂ) = 1
  rw [← UniformResponse.phaseExp_add,← add_assoc,charge_cancellation,
    UniformResponse.phaseExp_zero,one_smul]

end
end PrimitiveStanding.CentralKernel
