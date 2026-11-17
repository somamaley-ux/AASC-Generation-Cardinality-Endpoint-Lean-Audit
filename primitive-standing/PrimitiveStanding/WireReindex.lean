import PrimitiveStanding.TensorWires

/-! Structural tensor wire isomorphisms for the finite-use grammar of
Prop.4.5. They only reorder/group existing wires; no equality between
different nominal atom sorts is introduced. Matrices and their basis
naturality are computed, not supplied as generator properties. -/
namespace PrimitiveStanding.WireReindex
open Matrix TensorWires ComplexConjugate
open scoped Kronecker
noncomputable section
universe u v
variable {S : Type v}

inductive Iso : Shape S → Shape S → Type v where
  | identity (a) : Iso a a
  | reverse {a b} (e : Iso a b) : Iso b a
  | compose {a b c} (e : Iso a b) (f : Iso b c) : Iso a c
  | tensor {a b c d} (e : Iso a b) (f : Iso c d) : Iso (.tensor a c) (.tensor b d)
  | swap (a b) : Iso (.tensor a b) (.tensor b a)
  | associate (a b c) : Iso (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  | leftUnit (a) : Iso (.tensor .unit a) a
  | rightUnit (a) : Iso (.tensor a .unit) a
  | dual (a b) (e : Iso a b) : Iso (.dual a) (.dual b)
  | dualTensor (a b) : Iso (.dual (.tensor a b)) (.tensor (.dual a) (.dual b))
  | dualUnit : Iso (.dual .unit) .unit
  | doubleDual (a) : Iso (.dual (.dual a)) a

def atoms : Shape S → Multiset S
  | .atom s => {s}
  | .unit => 0
  | .tensor a b => atoms a + atoms b
  | .dual a => atoms a

theorem atoms_conserved {a b : Shape S} (e : Iso a b) : atoms a = atoms b := by
  induction e with
  | identity a => rfl
  | reverse e he => exact he.symm
  | compose e f he hf => exact he.trans hf
  | tensor e f he hf => exact congrArg₂ (· + ·) he hf
  | swap a b => exact add_comm _ _
  | associate a b c => exact add_assoc _ _ _
  | leftUnit a => exact zero_add _
  | rightUnit a => exact add_zero _
  | dual a b e he => exact he
  | dualTensor a b => rfl
  | dualUnit => rfl
  | doubleDual a => rfl

variable (V : S → Type u) [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]

instance unitUnique : Unique (Index V .unit) :=
  inferInstanceAs (Unique (ULift.{u} (Fin 1)))

def equiv : ∀ {a b}, Iso a b → Index V a ≃ Index V b
  | _,_,.identity _ => Equiv.refl _
  | _,_,.reverse e => (equiv e).symm
  | _,_,.compose e f => (equiv e).trans (equiv f)
  | _,_,.tensor e f => Equiv.prodCongr (equiv e) (equiv f)
  | _,_,.swap _ _ => Equiv.prodComm _ _
  | _,_,.associate _ _ _ => Equiv.prodAssoc _ _ _
  | _,_,.leftUnit _ => (Equiv.prodComm _ _).trans (Equiv.prodUnique _ _)
  | _,_,.rightUnit _ => Equiv.prodUnique _ _
  | _,_,.dual a b e => equiv (a := a) (b := b) e
  | _,_,.dualTensor _ _ => Equiv.refl _
  | _,_,.dualUnit => Equiv.refl _
  | _,_,.doubleDual _ => Equiv.refl _

theorem frame_compat (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) {a b} (e : Iso a b)
    (i j : Index V a) :
    frame V U a i j = frame V U b (equiv V e i) (equiv V e j) := by
  induction e with
  | identity a => rfl
  | @reverse a b e he =>
    simpa only [equiv,Equiv.apply_symm_apply] using (he (equiv V e |>.symm i) (equiv V e |>.symm j)).symm
  | compose e f he hf => exact (he i j).trans (hf _ _)
  | tensor e f he hf =>
    change frame V U _ i.1 j.1 * frame V U _ i.2 j.2 = _
    exact congrArg₂ (· * ·) (he i.1 j.1) (hf i.2 j.2)
  | swap a b =>
    change frame V U a i.1 j.1 * frame V U b i.2 j.2 =
      frame V U b i.2 j.2 * frame V U a i.1 j.1
    ring
  | associate a b c =>
    change (frame V U a i.1.1 j.1.1 * frame V U b i.1.2 j.1.2) * frame V U c i.2 j.2 =
      frame V U a i.1.1 j.1.1 * (frame V U b i.1.2 j.1.2 * frame V U c i.2 j.2)
    ring
  | leftUnit a =>
    change (1 : Matrix (Index V .unit) (Index V .unit) ℂ) i.1 j.1 * frame V U a i.2 j.2 = _
    simp only [Matrix.one_apply,Subsingleton.elim i.1 j.1,ite_true,one_mul]
    rfl
  | rightUnit a =>
    change frame V U a i.1 j.1 * (1 : Matrix (Index V .unit) (Index V .unit) ℂ) i.2 j.2 = _
    simp only [Matrix.one_apply,Subsingleton.elim i.2 j.2,ite_true,mul_one]
    rfl
  | dual a b e he =>
    change conj (frame V U a i j) = conj (frame V U b (equiv V e i) (equiv V e j))
    exact congrArg conj (he i j)
  | dualTensor a b =>
    change conj (frame V U a i.1 j.1 * frame V U b i.2 j.2) =
      conj (frame V U a i.1 j.1) * conj (frame V U b i.2 j.2)
    exact map_mul (starRingEnd ℂ) _ _
  | dualUnit =>
    change conj ((1 : Matrix (Index V .unit) (Index V .unit) ℂ) i j) =
      (1 : Matrix (Index V .unit) (Index V .unit) ℂ) i j
    simp [Matrix.one_apply]
  | doubleDual a =>
    change conj (conj (frame V U a i j)) = frame V U a i j
    exact Complex.conj_conj _

def matrix {A B : Type u} [DecidableEq B] (e : A ≃ B) : Matrix A B ℂ :=
  fun i j => if e i = j then 1 else 0

theorem natural_matrix {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Matrix.unitaryGroup A ℂ) (W : Matrix.unitaryGroup B ℂ) (e : A ≃ B)
    (h : ∀ i j, U i j = W (e i) (e j)) :
    MatrixTransport.act U W (matrix e) = matrix e := by
  have hc : (U : Matrix A A ℂ) * matrix e = matrix e * (W : Matrix B B ℂ) := by
    ext i j
    simp only [Matrix.mul_apply,matrix,mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [e.apply_eq_iff_eq_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simpa only [Equiv.apply_symm_apply] using h i (e.symm j)
  rw [MatrixTransport.act,hc,Matrix.mul_assoc,MatrixTransport.mul_adjoint,Matrix.mul_one]

theorem natural (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) {a b} (e : Iso a b) :
    MatrixTransport.act (frame V U a) (frame V U b) (matrix (equiv V e)) = matrix (equiv V e) :=
  natural_matrix _ _ _ (frame_compat V U e)

end
end PrimitiveStanding.WireReindex
