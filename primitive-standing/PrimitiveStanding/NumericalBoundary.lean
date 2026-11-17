import PrimitiveStanding.SpectralKernel
import PrimitiveStanding.PacketAlgebra

/-! Exact Prop.4.4 neutral point, DOI 22877229 pp.16–17, SHA dec4b1c… .
Companion numerical-point-source-contract.json and exact TeX consulted.
This is O diag(1,2,4) Oᵀ from the displayed packet, not the different
uniform neutral family. The exact 8t² remainder and displayed weaker
16t²/254÷1225 bound are proved on the original 1/100 interval. -/
namespace PrimitiveStanding.NumericalBoundary
open Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

def O : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (PacketAlgebra.O i j : ℂ)
def N : Matrix (Fin 3) (Fin 3) ℂ := fun i j => (PacketAlgebra.N₀ i j : ℂ)
def eigenvalues : Fin 3 → ℝ := ![1,2,4]

theorem O_unitary : O * O.conjTranspose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [O,PacketAlgebra.O,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

theorem O_det_one : O.det = 1 := by
  norm_num [O,PacketAlgebra.O,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def frame : Matrix.unitaryGroup (Fin 3) ℂ := ⟨O,Matrix.mem_unitaryGroup_iff.mpr O_unitary⟩

theorem response_eq : SpectralKernel.response frame eigenvalues = N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [SpectralKernel.response,frame,O,N,eigenvalues,PacketAlgebra.O,PacketAlgebra.N₀,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Matrix.diagonal]

def evolution (t : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  SpectralKernel.evolution frame eigenvalues t

theorem evolution_eq_exp (t : ℝ) : (evolution t : Matrix (Fin 3) (Fin 3) ℂ) =
    NormedSpace.exp ((-Complex.I*t) • N) := by
  rw [←response_eq]
  exact SpectralKernel.evolution_eq_exp frame eigenvalues t

theorem evolution_zero : evolution 0 = 1 := SpectralKernel.evolution_zero frame eigenvalues

theorem evolution_add (s t : ℝ) : evolution (s+t) = evolution s * evolution t :=
  SpectralKernel.evolution_add frame eigenvalues s t

theorem N_spectrum : spectrum ℂ N = Set.range (fun i => (eigenvalues i : ℂ)) := by
  rw [←response_eq]
  exact SpectralKernel.spectrum_response frame eigenvalues

theorem remainder_bound (t : ℝ) (i j : Fin 3) :
    ‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) i j -
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + Complex.I*t*N i j‖ ≤ 8*t^2 := by
  have hd : ∀ k, |eigenvalues k| ≤ 4 := by intro k; fin_cases k <;> norm_num [eigenvalues]
  have h := SpectralKernel.remainder_bound frame eigenvalues 4 (by norm_num) hd t i j
  rw [response_eq] at h
  convert h using 1; ring

theorem entry_norm_lower {i j : Fin 3} (hij : i ≠ j) : (18/49 : ℝ) ≤ ‖N j i‖ := by
  fin_cases i <;> fin_cases j <;> norm_num [N,PacketAlgebra.N₀] at *

theorem printed_remainder_bound (t : ℝ) (i j : Fin 3) :
    ‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) i j -
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + Complex.I*t*N i j‖ ≤ 16*t^2 := by
  nlinarith [remainder_bound t i j,sq_nonneg t]

theorem offdiagonal_lower (t : ℝ) (ht : 0 ≤ t) {i j : Fin 3} (hij : i ≠ j) :
    (18/49)*t-8*t^2 ≤ ‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i‖ := by
  have h := remainder_bound t j i
  rw [Matrix.one_apply_ne hij.symm,sub_zero] at h
  have he := norm_sub_le ((evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i + Complex.I*t*N j i)
    ((evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i)
  simp only [add_sub_cancel_left,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,one_mul] at he
  nlinarith [mul_le_mul_of_nonneg_left (entry_norm_lower hij) ht]

/-- The exact printed lower bound, with the source's original time domain. -/
theorem simultaneous_transfer (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/100)
    {i j : Fin 3} (hij : i ≠ j) :
    (254/1225)*t ≤ ‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i‖ ∧
      (evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i ≠ 0 := by
  have hl := offdiagonal_lower t ht.le hij
  have hm : 0 ≤ t*(1/100-t) := mul_nonneg ht.le (sub_nonneg.mpr hs)
  have hb : (254/1225)*t ≤ ‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i‖ := by
    nlinarith [sq_nonneg t]
  refine ⟨hb,?_⟩
  intro he
  rw [he,norm_zero] at hb
  linarith

def readout (t : ℝ) (i j : Fin 3) : ℂ := Matrix.trace
  (UniformResponse.occurrence j * (evolution t : Matrix (Fin 3) (Fin 3) ℂ) *
    UniformResponse.occurrence i * (evolution t : Matrix (Fin 3) (Fin 3) ℂ).conjTranspose)

theorem readout_eq (t : ℝ) (i j : Fin 3) :
    readout t i j = (‖(evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i‖^2 : ℝ) := by
  unfold readout
  simp only [UniformResponse.occurrence,Matrix.mul_assoc,Matrix.trace_single_mul,one_smul]
  simp [Matrix.mul_apply,Matrix.single,ite_and,Matrix.conjTranspose_apply,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem readout_positive (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/100)
    {i j : Fin 3} (hij : i ≠ j) : 0 < (readout t i j).re := by
  rw [readout_eq,Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr (simultaneous_transfer t ht hs hij).2)

theorem readout_normalized (t : ℝ) (i : Fin 3) : ∑ j, readout t i j = 1 := by
  simp only [readout_eq]
  rw [←Complex.ofReal_sum]
  have h := CoherentBoundary.row_square_sum (star (evolution t)) i
  change (∑ j, ‖conj ((evolution t : Matrix (Fin 3) (Fin 3) ℂ) j i)‖^2) = 1 at h
  simp only [Complex.norm_conj] at h
  rw [h]
  norm_num

theorem nonconserved {i j : Fin 3} (hij : i ≠ j) :
    ¬Commute (UniformResponse.occurrence i) N := by
  intro hc
  have he := congrFun (congrFun hc.eq i) j
  have hn : N i j ≠ 0 := by
    have h := entry_norm_lower hij.symm
    intro hz
    rw [hz,norm_zero] at h
    norm_num at h
  apply hn
  simpa [UniformResponse.occurrence,Matrix.mul_apply,Matrix.single,ite_and,hij] using he

end
end PrimitiveStanding.NumericalBoundary
