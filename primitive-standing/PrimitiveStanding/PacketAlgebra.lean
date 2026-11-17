import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! Algebraic components of PDF pp.13–17, Props.4.1 and 4.4.
The exact PDF and matrix occurrences were consulted before construction.
These computations do not stand in for representation licensing, Yukawa
square roots, the coherent boundary estimate, or the full physical receipt. -/
namespace PrimitiveStanding.PacketAlgebra
open Matrix
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The four independent anomaly equations force a shared multiplicity,
without fixing its value. Neutral singlets do not enter these equations. -/
theorem shared_multiplicity (nQ nu nd nL ne : ℕ)
    (h₁ : (2 : ℤ) * nQ - nu - nd = 0)
    (h₂ : (nQ : ℤ) - 2 * nu + nd = 0)
    (h₃ : (nQ : ℤ) - nL = 0)
    (h₄ : (nQ : ℤ) - 2 * nu + nd - nL + ne = 0) :
    nQ = nu ∧ nu = nd ∧ nd = nL ∧ nL = ne := by omega

theorem yukawa_hypercharges :
    (-(1/6 : ℚ) - 1/2 + 2/3 = 0) ∧
    (-(1/6 : ℚ) + 1/2 - 1/3 = 0) ∧
    ((1/2 : ℚ) + 1/2 - 1 = 0) := by norm_num

theorem local_anomaly_sums :
    ((2 : ℚ) - 1 - 1 = 0) ∧
    (2*(1/6 : ℚ)*(1/2) - (2/3)*(1/2) + (1/3)*(1/2) = 0) ∧
    (3*(1/6 : ℚ)*(1/2) - (1/2)*(1/2) = 0) ∧
    (6*(1/6 : ℚ)^3 - 3*(2/3)^3 + 3*(1/3)^3 - 2*(1/2)^3 + 1 = 0) ∧
    ((1 : ℚ) - 2 + 1 - 1 + 1 = 0) := by norm_num

theorem weak_doublets_even (n : ℕ) : Even (4*n) := ⟨2*n,by omega⟩

def A : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0; 0,4,0; 0,0,9]
def B : Matrix (Fin 3) (Fin 3) ℂ := !![10,1,1; 1,20,Complex.I; 1,-Complex.I,30]
def C : Matrix (Fin 3) (Fin 3) ℂ := !![1,0,0; 0,9,0; 0,0,25]
def P (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single i i 1

theorem B_hermitian : B.conjTranspose = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.conjTranspose_apply]

theorem pair_response (i j : Fin 3) (h : i ≠ j) :
    Matrix.trace (P i * B * P j * B) = 1 := by
  have formula : Matrix.trace (P i * B * P j * B) = B i j * B j i := by
    simp only [P,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
    simp [Matrix.mul_apply,Matrix.single,ite_and]
  rw [formula]
  fin_cases i <;> fin_cases j <;>
    norm_num [B] at *

theorem triangle_response : Matrix.trace (P 0 * B * P 1 * B * P 2 * B) = Complex.I := by
  have formula : Matrix.trace (P 0 * B * P 1 * B * P 2 * B) = B 0 1 * B 1 2 * B 2 0 := by
    simp only [P,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
    simp [Matrix.mul_apply,Matrix.single,eq_comm,mul_assoc,ite_and]
  rw [formula]
  norm_num [B,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem commutator_cube : Matrix.trace ((A * B - B * A)^3) = 720 * Complex.I := by
  norm_num [A,B,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,
    pow_succ,Complex.ext_iff,Complex.mul_re,Complex.mul_im]

def O : Matrix (Fin 3) (Fin 3) ℚ :=
  !![-6/7,2/7,3/7; 2/7,-3/7,6/7; 3/7,6/7,2/7]
def N₀ : Matrix (Fin 3) (Fin 3) ℚ :=
  !![80/49,48/49,30/49; 48/49,166/49,18/49; 30/49,18/49,97/49]
def D : Matrix (Fin 3) (Fin 3) ℚ := !![1,0,0; 0,2,0; 0,0,4]

theorem O_orthogonal : O * O.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [O,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

theorem O_det_one : O.det = 1 := by
  norm_num [O,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem neutral_diagonalization : O * D * O.transpose = N₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [O,D,N₀,Matrix.mul_apply,Fin.sum_univ_succ]

theorem neutral_offdiagonal_positive (i j : Fin 3) (h : i ≠ j) : 0 < N₀ i j := by
  fin_cases i <;> fin_cases j <;> norm_num [N₀] at *

end PrimitiveStanding.PacketAlgebra
