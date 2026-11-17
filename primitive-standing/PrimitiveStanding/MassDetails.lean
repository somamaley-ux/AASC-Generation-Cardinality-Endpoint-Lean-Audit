import PrimitiveStanding.HiggsBridge
import PrimitiveStanding.SharedMatrixPacket

/-! Explicit mass-scale and neutral-tensor consequences of the common
Higgs fixation in Theorem 4.2. Nondegeneracy is proved after scaling; the
neutral coefficient's symmetry and actual inverse domain are exported. -/
namespace PrimitiveStanding.MassDetails
open Matrix TypedReceiver
open scoped ComplexOrder MatrixOrder
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem simple_smul (A : Matrix I I ℂ) (hA : SeparatedSpectrum.SimpleSpectrum A)
    (a : ℂ) (ha : a ≠ 0) : SeparatedSpectrum.SimpleSpectrum (a • A) := by
  intro eigenvalue
  have heq : Module.End.eigenspace (Matrix.toLin' (a • A)) eigenvalue =
      Module.End.eigenspace (Matrix.toLin' A) (a⁻¹*eigenvalue) := by
    ext x
    simp only [Module.End.mem_eigenspace_iff]
    change (a • A) *ᵥ x = eigenvalue • x ↔ A *ᵥ x = (a⁻¹*eigenvalue) • x
    rw [Matrix.smul_mulVec]
    constructor
    · intro h
      have h' := congrArg (fun y : I → ℂ => a⁻¹ • y) h
      simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using h'
    · intro h
      rw [h,smul_smul,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [heq]
  exact hA _

theorem scaled_invertible (Y : Matrix I I ℂ) (hY : IsUnit Y) (a : ℂ) (ha : a ≠ 0) :
    MatrixTransport.InvertibleMap (a • Y) := by
  obtain ⟨z,rfl⟩ := hY
  refine ⟨a⁻¹ • (↑z⁻¹ : Matrix I I ℂ),?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.mul_inv,mul_inv_cancel₀ ha,one_smul]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.inv_mul,inv_mul_cancel₀ ha,one_smul]

theorem mass_response {A B : Type*} [Fintype B] (v : ℝ) (Y : Matrix A B ℂ) :
    HiggsBridge.mass v Y * (HiggsBridge.mass v Y).conjTranspose =
      (((v^2/2 : ℝ) : ℂ) • (Y*Y.conjTranspose)) := by
  rw [HiggsBridge.mass,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  rw [←sq,div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem coefficient_symmetric (μ v : ℝ) :
    (NeutralResponse.coefficient (I := I) μ v).transpose = NeutralResponse.coefficient μ v := by
  simp only [NeutralResponse.coefficient,Matrix.transpose_smul,NeutralResponse.sqrt_symmetric]

theorem neutral_mass_invertible (μ : ℝ) (hμ : 0 < μ) :
    MatrixTransport.InvertibleMap (NeutralResponse.mass (I := I) μ) := by
  apply scaled_invertible (CFC.sqrt (NeutralResponse.response (I := I)))
  · exact (CFC.isUnit_sqrt_iff (NeutralResponse.response (I := I))
      (NeutralResponse.response_posDef (I := I)).posSemidef.nonneg).mpr
        (NeutralResponse.response_posDef (I := I)).isUnit
  · exact_mod_cast ne_of_gt hμ

theorem coefficient_invertible (μ v : ℝ) (hμ : 0 < μ) (hv : 0 < v) :
    MatrixTransport.InvertibleMap (NeutralResponse.coefficient (I := I) μ v) := by
  apply scaled_invertible (CFC.sqrt (NeutralResponse.response (I := I)))
  · exact (CFC.isUnit_sqrt_iff (NeutralResponse.response (I := I))
      (NeutralResponse.response_posDef (I := I)).posSemidef.nonneg).mpr
        (NeutralResponse.response_posDef (I := I)).isUnit
  · exact_mod_cast ne_of_gt (div_pos (mul_pos (by norm_num : (0:ℝ)<2) hμ) (sq_pos_of_pos hv))

theorem charged_scaled [Nonempty I] (c : Cochain I Phase) (v : ℝ) (hv : 0 < v) :
    let a : ℂ := ((v^2/2 : ℝ) : ℂ)
    (a • SharedMatrixPacket.A (I := I)).PosDef ∧
    (a • UniformResponse.response c UniformResponse.chosenDiagonal).PosDef ∧
    (a • SharedMatrixPacket.C (I := I)).PosDef ∧
    SeparatedSpectrum.SimpleSpectrum (a • SharedMatrixPacket.A (I := I)) ∧
    SeparatedSpectrum.SimpleSpectrum (a • UniformResponse.response c UniformResponse.chosenDiagonal) ∧
    SeparatedSpectrum.SimpleSpectrum (a • SharedMatrixPacket.C (I := I)) := by
  have ha : (0 : ℂ) < ((v^2/2 : ℝ) : ℂ) := by exact_mod_cast (div_pos (sq_pos_of_pos hv) (by norm_num : (0:ℝ)<2))
  exact ⟨SharedMatrixPacket.A_posDef.smul ha,(UniformResponse.chosen_response_posDef c).smul ha,
    SharedMatrixPacket.C_posDef.smul ha,simple_smul _ SharedMatrixPacket.A_simple _ (ne_of_gt ha),
    simple_smul _ (SeparatedSpectrum.chosen_response_simple c) _ (ne_of_gt ha),
    simple_smul _ SharedMatrixPacket.C_simple _ (ne_of_gt ha)⟩

def Details (c : Cochain I Phase) (v μ : ℝ) : Prop :=
  (let a : ℂ := ((v^2/2 : ℝ) : ℂ);
    (a • SharedMatrixPacket.A (I := I)).PosDef ∧
    (a • UniformResponse.response c UniformResponse.chosenDiagonal).PosDef ∧
    (a • SharedMatrixPacket.C (I := I)).PosDef ∧
    SeparatedSpectrum.SimpleSpectrum (a • SharedMatrixPacket.A (I := I)) ∧
    SeparatedSpectrum.SimpleSpectrum (a • UniformResponse.response c UniformResponse.chosenDiagonal) ∧
    SeparatedSpectrum.SimpleSpectrum (a • SharedMatrixPacket.C (I := I))) ∧
  (NeutralResponse.response (I := Copy .leptonLeft I)).PosDef ∧
  SeparatedSpectrum.SimpleSpectrum (NeutralResponse.response (I := Copy .leptonLeft I)) ∧
  (NeutralResponse.coefficient (I := Copy .leptonLeft I) μ v).transpose =
    NeutralResponse.coefficient μ v ∧
  MatrixTransport.InvertibleMap (NeutralResponse.mass (I := Copy .leptonLeft I) μ) ∧
  MatrixTransport.InvertibleMap (NeutralResponse.coefficient (I := Copy .leptonLeft I) μ v)

theorem details [Nonempty I] (c : Cochain I Phase) (v μ : ℝ) (hv : 0 < v) (hμ : 0 < μ) :
    Details c v μ :=
  ⟨charged_scaled c v hv,NeutralResponse.response_posDef,NeutralResponse.response_simple,
    coefficient_symmetric μ v,neutral_mass_invertible μ hμ,coefficient_invertible μ v hμ hv⟩

end
end PrimitiveStanding.MassDetails
