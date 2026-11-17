import PrimitiveStanding.JointReceiver
import PrimitiveStanding.PositiveMatrixReceiver
import PrimitiveStanding.PacketAlgebra

/-! Exact charged A,B,C of Proposition 4.4. The numerical packet and
source contract were consulted before construction; all mass responses,
square roots, simple spectra and live phase are proved, not input fields. -/
namespace PrimitiveStanding.NumericalCharged
open Matrix TypedReceiver
open scoped ComplexOrder MatrixOrder
noncomputable section

def a : Fin 3 → ℝ := ![1,4,9]
def c : Fin 3 → ℝ := ![1,9,25]
def d : Fin 3 → ℝ := ![10,20,30]
def edges : Cochain (Fin 3) Phase := singleEdge 1 2 (by decide) quarterTurn

theorem A_eq : PacketAlgebra.A = Matrix.diagonal (fun i => (a i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [PacketAlgebra.A,a,Matrix.diagonal]

theorem C_eq : PacketAlgebra.C = Matrix.diagonal (fun i => (c i : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [PacketAlgebra.C,c,Matrix.diagonal]

theorem B_eq : UniformResponse.response edges d = PacketAlgebra.B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [UniformResponse.response,edges,singleEdge,d,PacketAlgebra.B,
      UniformResponse.phaseExp_neg,PositiveMatrixReceiver.quarter_response,Fin.ext_iff]

theorem a_injective : Function.Injective a := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [a]

theorem c_injective : Function.Injective c := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [c]

theorem d_admissible (i : Fin 3) : ((Fintype.card (Fin 3)-1 : ℕ) : ℝ) < d i := by
  fin_cases i <;> norm_num [d]

theorem A_posDef : PacketAlgebra.A.PosDef := by
  rw [A_eq]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [a]

theorem C_posDef : PacketAlgebra.C.PosDef := by
  rw [C_eq]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num [c]

theorem B_posDef : PacketAlgebra.B.PosDef := by
  rw [←B_eq]
  exact UniformResponse.response_posDef edges d d_admissible

theorem A_simple : SeparatedSpectrum.SimpleSpectrum PacketAlgebra.A := by
  rw [A_eq]
  exact SeparatedSpectrum.diagonal_simple a a_injective

theorem C_simple : SeparatedSpectrum.SimpleSpectrum PacketAlgebra.C := by
  rw [C_eq]
  exact SeparatedSpectrum.diagonal_simple c c_injective

theorem B_simple : SeparatedSpectrum.SimpleSpectrum PacketAlgebra.B := by
  rw [←B_eq]
  apply SeparatedSpectrum.response_simple
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [d] at *

def Yu : Matrix (Copy .quarkLeft (Fin 3)) (Copy .upRight (Fin 3)) ℂ :=
  displayedMap .quarkLeft .upRight (CFC.sqrt PacketAlgebra.A)
def Yd : Matrix (Copy .quarkLeft (Fin 3)) (Copy .downRight (Fin 3)) ℂ :=
  displayedMap .quarkLeft .downRight (CFC.sqrt PacketAlgebra.B)
def Ye : Matrix (Copy .leptonLeft (Fin 3)) (Copy .chargedRight (Fin 3)) ℂ :=
  displayedMap .leptonLeft .chargedRight (CFC.sqrt PacketAlgebra.C)

theorem Yu_response : Yu*Yu.conjTranspose = displayedMap .quarkLeft .quarkLeft PacketAlgebra.A := by
  rw [Yu,displayedMap_response,SharedMatrixPacket.sqrt_response _ A_posDef]
theorem Yd_response : Yd*Yd.conjTranspose = displayedMap .quarkLeft .quarkLeft PacketAlgebra.B := by
  rw [Yd,displayedMap_response,SharedMatrixPacket.sqrt_response _ B_posDef]
theorem Ye_response : Ye*Ye.conjTranspose = displayedMap .leptonLeft .leptonLeft PacketAlgebra.C := by
  rw [Ye,displayedMap_response,SharedMatrixPacket.sqrt_response _ C_posDef]

theorem live : Live (phaseClass edges) := by
  apply (live_iff_triangle _).mpr
  refine ⟨1,2,0,?_⟩
  simpa only [triangleReader_class,edges,singleEdge_triangle
    (a := (1 : Fin 3)) (b := 2) (c := 0) (by decide)] using quarterTurn_reversal_sensitive

theorem weakCP_violated : ¬PhysicalQuotient.WeakCP a d edges := by
  exact fun h => ((PhysicalQuotient.weakCP_iff_not_live a a_injective d edges).mp h) live

theorem charged_mass_invertible (v : ℝ) (hv : 0 < v) :
    MatrixTransport.InvertibleMap (HiggsBridge.mass v Yu) ∧
    MatrixTransport.InvertibleMap (HiggsBridge.mass v Yd) ∧
    MatrixTransport.InvertibleMap (HiggsBridge.mass v Ye) := by
  refine ⟨?_,?_,?_⟩
  · exact HiggsBridge.mass_invertible v hv .quarkLeft .upRight _
      ((CFC.isUnit_sqrt_iff PacketAlgebra.A A_posDef.posSemidef.nonneg).mpr A_posDef.isUnit)
  · exact HiggsBridge.mass_invertible v hv .quarkLeft .downRight _
      ((CFC.isUnit_sqrt_iff PacketAlgebra.B B_posDef.posSemidef.nonneg).mpr B_posDef.isUnit)
  · exact HiggsBridge.mass_invertible v hv .leptonLeft .chargedRight _
      ((CFC.isUnit_sqrt_iff PacketAlgebra.C C_posDef.posSemidef.nonneg).mpr C_posDef.isUnit)

def intrinsicInventory := IntrinsicProjectors.Inventory (fun i => (a i : ℂ))
def intrinsicEquiv : Fin 3 ≃ intrinsicInventory :=
  IntrinsicProjectors.inventoryEquiv _ (Complex.ofReal_injective.comp a_injective)

end
end PrimitiveStanding.NumericalCharged
