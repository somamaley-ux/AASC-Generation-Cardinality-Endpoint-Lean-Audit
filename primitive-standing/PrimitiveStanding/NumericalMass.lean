import PrimitiveStanding.NumericalBoundary
import PrimitiveStanding.MassDetails

/-! Prop.4.4's exact O diag(1,sqrt 2,2) Oᵀ neutral mass, its positivity,
common Higgs coefficient and actual inverse domains. Same source contract
as NumericalBoundary; no replacement by the uniform neutral family. -/
namespace PrimitiveStanding.NumericalMass
open Matrix ComplexConjugate NumericalBoundary
open scoped ComplexOrder MatrixOrder
noncomputable section

def roots : Fin 3 → ℝ := ![1,Real.sqrt 2,2]
def rootMatrix : Matrix (Fin 3) (Fin 3) ℂ := SpectralKernel.response frame roots
def mass (mu : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (mu : ℂ) • rootMatrix
def coefficient (mu v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := ((2/v^2 : ℝ) : ℂ) • mass mu

theorem root_positive (i : Fin 3) : 0 < roots i := by
  fin_cases i <;> norm_num [roots]

theorem root_posDef : rootMatrix.PosDef := by
  have hd : (Matrix.diagonal (fun i => (roots i : ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    exact_mod_cast root_positive i
  exact hd.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit (Unitary.toUnits frame).isUnit)

theorem N_posDef : N.PosDef := by
  rw [←response_eq]
  have hd : (Matrix.diagonal (fun i => (eigenvalues i : ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [eigenvalues]
  exact hd.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit (Unitary.toUnits frame).isUnit)

theorem root_square : rootMatrix*rootMatrix = N := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hd : Matrix.diagonal (fun i => (roots i : ℂ)) * Matrix.diagonal (fun i => (roots i : ℂ)) =
      Matrix.diagonal (fun i => (eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [roots,eigenvalues,←sq,hs]
  have hq : (frame : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose * frame = 1 :=
    Unitary.coe_star_mul_self frame
  rw [←response_eq]
  unfold rootMatrix SpectralKernel.response
  calc
    _ = (frame : Matrix (Fin 3) (Fin 3) ℂ) * Matrix.diagonal (fun i => (roots i : ℂ)) *
        ((frame : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose * frame) *
        Matrix.diagonal (fun i => (roots i : ℂ)) *
        (frame : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose := by noncomm_ring
    _ = _ := by
      rw [hq,mul_one,Matrix.mul_assoc (frame : Matrix (Fin 3) (Fin 3) ℂ)
        (Matrix.diagonal (fun i => (roots i : ℂ)))
        (Matrix.diagonal (fun i => (roots i : ℂ))),hd]

theorem root_symmetric : rootMatrix.transpose = rootMatrix := by
  have hr : O.conjTranspose = O.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [O,PacketAlgebra.O,Matrix.conjTranspose_apply]
  change (O * Matrix.diagonal (fun i => (roots i : ℂ)) * O.conjTranspose).transpose =
    O * Matrix.diagonal (fun i => (roots i : ℂ)) * O.conjTranspose
  rw [hr,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.diagonal_transpose,Matrix.mul_assoc]

theorem mass_symmetric (mu : ℝ) : (mass mu).transpose = mass mu := by
  simp only [mass,Matrix.transpose_smul,root_symmetric]

theorem mass_response (mu : ℝ) : (mass mu).conjTranspose * mass mu = (mu^2 : ℂ) • N := by
  rw [mass,Matrix.conjTranspose_smul,root_posDef.1.eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,root_square]
  congr 1
  ring

theorem coefficient_symmetric (mu v : ℝ) :
    (coefficient mu v).transpose = coefficient mu v := by
  simp only [coefficient,Matrix.transpose_smul,mass_symmetric]

theorem common_higgs (mu v : ℝ) (hv : 0 < v) :
    (((v^2/2 : ℝ) : ℂ) • coefficient mu v) = mass mu := by
  simp only [coefficient,smul_smul,←Complex.ofReal_mul]
  have hs : v^2/2*(2/v^2) = 1 := by field_simp [ne_of_gt hv]
  rw [hs,Complex.ofReal_one,one_smul]

theorem mass_invertible (mu : ℝ) (hm : 0 < mu) : MatrixTransport.InvertibleMap (mass mu) := by
  exact MassDetails.scaled_invertible rootMatrix root_posDef.isUnit (mu : ℂ)
    (by exact_mod_cast ne_of_gt hm)

theorem coefficient_invertible (mu v : ℝ) (hm : 0 < mu) (hv : 0 < v) :
    MatrixTransport.InvertibleMap (coefficient mu v) := by
  unfold coefficient mass
  rw [smul_smul]
  apply MassDetails.scaled_invertible rootMatrix root_posDef.isUnit
  have hs : (2/v^2 : ℝ)*mu ≠ 0 := ne_of_gt (by positivity)
  exact_mod_cast hs

end
end PrimitiveStanding.NumericalMass
