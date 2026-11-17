import PrimitiveStanding.YukawaContractions

/-! One Higgs doublet, common fixation and actual charged mass bridge,
Section 4 pp.14-17. The inherited SM-3 mass-response-slot interpretation
and Def.2.1/Thm.4.2 Companion contract were consulted. -/
namespace PrimitiveStanding.HiggsBridge
open Matrix GaugeReceiver GaugeContractions YukawaContractions ComplexConjugate
noncomputable section

def action : Gauge →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := character 3 g • (weak g : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := by simp
  map_mul' g h := by
    change character 3 (g*h) • (weak (g*h) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [map_mul,map_mul]
    simp only [Submonoid.coe_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm (character 3 g) (character 3 h)]

theorem action_unitary (g : Gauge) : action g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (character 3 g • (weak g : Matrix (Fin 2) (Fin 2) ℂ)) *
    (character 3 g • (weak g : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose = 1
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    MatrixTransport.mul_adjoint,Complex.star_def,character_unit,one_smul]

theorem transform_eq_action (g : Gauge) (h : Fin 2 → ℂ) :
    higgsTransform g h = action g *ᵥ h := by
  exact (Matrix.smul_mulVec _ _ _).symm

def normSquare (h : Fin 2 → ℂ) : ℝ := (pairing h h).re
def potential (ell v : ℝ) (h : Fin 2 → ℂ) : ℝ := ell * (normSquare h - v^2/2)^2
def vacuum (v : ℝ) : Fin 2 → ℂ := ![0,((v/Real.sqrt 2 : ℝ) : ℂ)]

theorem normSquare_invariant (g : Gauge) (h : Fin 2 → ℂ) :
    normSquare (higgsTransform g h) = normSquare h := by
  unfold normSquare higgsTransform
  rw [pairing_smul,pairing_unitary]
  have hc : conj (character 3 g) * character 3 g = 1 := by
    rw [mul_comm]; exact character_unit 3 g
  rw [hc,one_mul]

theorem potential_invariant (ell v : ℝ) (g : Gauge) (h : Fin 2 → ℂ) :
    potential ell v (higgsTransform g h) = potential ell v h := by
  simp only [potential,normSquare_invariant]

theorem potential_nonneg (ell v : ℝ) (hell : 0 < ell) (h : Fin 2 → ℂ) :
    0 ≤ potential ell v h := mul_nonneg hell.le (sq_nonneg _)

theorem vacuum_normSquare (v : ℝ) : normSquare (vacuum v) = v^2/2 := by
  simp only [normSquare,pairing,dotProduct,vacuum,Fin.sum_univ_succ,
    Pi.star_apply,Matrix.cons_val_zero,Complex.star_def,map_zero,zero_mul,zero_add]
  norm_num
  rw [← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem vacuum_minimum (ell v : ℝ) : potential ell v (vacuum v) = 0 := by
  rw [potential,vacuum_normSquare,sub_self,zero_pow (by decide),mul_zero]

theorem vacuum_nonzero (v : ℝ) (hv : 0 < v) : vacuum v ≠ 0 := by
  intro hz
  have h := congrFun hz (1 : Fin 2)
  have hn : v / Real.sqrt 2 ≠ 0 := div_ne_zero (ne_of_gt hv) (by positivity)
  apply hn
  exact_mod_cast (by simpa [vacuum] using h : ((v/Real.sqrt 2 : ℝ) : ℂ) = 0)

theorem central_trivial : action CentralKernel.central = 1 := by
  change character 3 CentralKernel.central •
    Matrix.diagonal (fun _ : Fin 2 => UniformResponse.phaseExp CentralKernel.half) = 1
  rw [CentralKernel.scalar_diagonal,smul_smul]
  change (UniformResponse.phaseExp ((3:ℤ) • CentralKernel.sixth) *
    UniformResponse.phaseExp CentralKernel.half) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [← UniformResponse.phaseExp_add]
  have hp : (3:ℤ) • CentralKernel.sixth + CentralKernel.half = 0 := by
    rw [CentralKernel.sixth,CentralKernel.half,← AddCircle.coe_zsmul,← AddCircle.coe_add]
    apply (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr
    exact ⟨1,by norm_num⟩
  rw [hp,UniformResponse.phaseExp_zero,one_smul]

open TypedReceiver
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem displayedMap_mul (r s t : Sector) (M N : Matrix I I ℂ) :
    displayedMap r s M * displayedMap s t N = displayedMap r t (M*N) := by
  unfold displayedMap
  exact Matrix.submatrix_mul_equiv _ _ _ (displayEquiv s I) _

omit [Fintype I] in
theorem displayedMap_one (s : Sector) : displayedMap s s (1 : Matrix I I ℂ) = 1 := by
  ext i j
  simp only [displayedMap,Matrix.submatrix_apply,Matrix.one_apply]
  simp only [(displayEquiv s I).injective.eq_iff]

theorem displayedMap_invertible (s t : Sector) (Y : Matrix I I ℂ) (hY : IsUnit Y) :
    MatrixTransport.InvertibleMap (displayedMap s t Y) := by
  obtain ⟨u,rfl⟩ := hY
  refine ⟨displayedMap t s (↑u⁻¹),?_,?_⟩
  · rw [displayedMap_mul,Units.mul_inv,displayedMap_one]
  · rw [displayedMap_mul,Units.inv_mul,displayedMap_one]

def mass (v : ℝ) {A B : Type*} (Y : Matrix A B ℂ) : Matrix A B ℂ :=
  ((v/Real.sqrt 2 : ℝ) : ℂ) • Y

theorem mass_invertible (v : ℝ) (hv : 0 < v) (s t : Sector)
    (Y : Matrix I I ℂ) (hY : IsUnit Y) :
    MatrixTransport.InvertibleMap (mass v (displayedMap s t Y)) := by
  obtain ⟨Z,hZ₁,hZ₂⟩ := displayedMap_invertible s t Y hY
  let a : ℂ := ((v/Real.sqrt 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast (ne_of_gt (div_pos hv (by positivity)))
  refine ⟨a⁻¹ • Z,?_,?_⟩
  · change (a • displayedMap s t Y) * (a⁻¹ • Z) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hZ₁,mul_inv_cancel₀ ha,one_smul]
  · change (a⁻¹ • Z) * (a • displayedMap s t Y) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hZ₂,inv_mul_cancel₀ ha,one_smul]

end
end PrimitiveStanding.HiggsBridge
