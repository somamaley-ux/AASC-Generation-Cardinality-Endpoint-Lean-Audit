import PrimitiveStanding.MatrixTransport

/-! Many-sorted spaces and lawful dual/tensor basis actions for Proposition
4.5. Atom names retain the physical source/target distinction. Tensor and
dual frames are computed from atom frames, not independently chosen. -/
namespace PrimitiveStanding.TensorWires
open Matrix ComplexConjugate
open scoped Kronecker
noncomputable section
universe u v

inductive Shape (S : Type v) where
  | atom (s : S)
  | unit
  | tensor (a b : Shape S)
  | dual (a : Shape S)
  deriving DecidableEq

variable {S : Type v} (V : S → Type u) [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]

def Index : Shape S → Type u
  | .atom s => V s
  | .unit => ULift.{u} (Fin 1)
  | .tensor a b => Index a × Index b
  | .dual a => Index a

instance indexFintype : (a : Shape S) → Fintype (Index V a)
  | .atom s => inferInstanceAs (Fintype (V s))
  | .unit => inferInstanceAs (Fintype (ULift (Fin 1)))
  | .tensor a b => @instFintypeProd _ _ (indexFintype a) (indexFintype b)
  | .dual a => indexFintype a

instance indexDecidableEq : (a : Shape S) → DecidableEq (Index V a)
  | .atom s => inferInstanceAs (DecidableEq (V s))
  | .unit => inferInstanceAs (DecidableEq (ULift (Fin 1)))
  | .tensor a b => @instDecidableEqProd _ _ (indexDecidableEq a) (indexDecidableEq b)
  | .dual a => indexDecidableEq a

def conjugateFrame {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) : Matrix.unitaryGroup A ℂ := by
  refine ⟨(U : Matrix A A ℂ).map conj, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change (U : Matrix A A ℂ).map conj * ((U : Matrix A A ℂ).map conj).conjTranspose = 1
  have hc : Function.Semiconj (conj : ℂ → ℂ) (star : ℂ → ℂ) (star : ℂ → ℂ) := by intro z; rfl
  rw [← Matrix.conjTranspose_map conj hc]
  rw [← Matrix.map_mul (f := starRingEnd ℂ),MatrixTransport.mul_adjoint]
  exact Matrix.map_one conj (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))

def frame (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) :
    (a : Shape S) → Matrix.unitaryGroup (Index V a) ℂ := by
  intro a
  induction a with
  | atom s => exact U s
  | unit => exact 1
  | tensor a b ha hb => exact MatrixTransport.tensorFrame ha hb
  | dual a ha => exact conjugateFrame ha

def rawCup (A : Type u) [DecidableEq A] : Matrix (A × A) (ULift.{u} (Fin 1)) ℂ :=
  fun p _ => if p.1 = p.2 then 1 else 0

theorem rawCup_natural {A : Type u} [Fintype A] [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) :
    MatrixTransport.act (MatrixTransport.tensorFrame U (conjugateFrame U))
      (1 : Matrix.unitaryGroup (ULift.{u} (Fin 1)) ℂ) (rawCup A) = rawCup A := by
  ext ⟨i,j⟩ k
  change (((U : Matrix A A ℂ) ⊗ₖ (U : Matrix A A ℂ).map conj) * rawCup A *
    (1 : Matrix (ULift.{u} (Fin 1)) (ULift.{u} (Fin 1)) ℂ).conjTranspose :
      Matrix (A × A) (ULift.{u} (Fin 1)) ℂ) (i,j) k = _
  rw [Matrix.conjTranspose_one,Matrix.mul_one,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.map_apply,rawCup]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have h := congrFun (congrFun (MatrixTransport.mul_adjoint U) i) j
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] using h

/-- Coevaluation is the actual delta tensor for a space and its dual. -/
def cup (a : Shape S) : Matrix (Index V (.tensor a (.dual a))) (Index V .unit) ℂ :=
  rawCup (Index V a)

theorem cup_natural (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) (a : Shape S) :
    MatrixTransport.act (frame V U (.tensor a (.dual a))) (frame V U .unit) (cup V a) = cup V a :=
  rawCup_natural (frame V U a)

end
end PrimitiveStanding.TensorWires
