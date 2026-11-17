import PrimitiveStanding.UniformResponse

/-! Prop.4.3, DOI 22877229 p.16, exact TeX §4 lines 165–193.
Actual sums along closed edge walks descend through vertex gradients.
The fan decomposition is proved afterwards, not used to define the loop.
Companion final-loop-audit-contract.json and read-only RoleOccupancy read. -/
namespace PrimitiveStanding.LoopReaders
noncomputable section
universe u v
variable {I : Type u} {B : Type v} [AddCommGroup B]

def edge (i j : I) : Cochain I B →+ B where
  toFun c := c.val i j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Consecutive edges, including the actual closing edge. -/
def walk (root current : I) : List I → (Cochain I B →+ B)
  | [] => edge current root
  | next :: tail => edge current next + walk root next tail

theorem walk_gradient (φ : I → B) (root current : I) (xs : List I) :
    walk root current xs (gradient φ) = φ root - φ current := by
  induction xs generalizing current with
  | nil => rfl
  | cons next tail ih =>
    change (φ next - φ current) + walk root next tail (gradient φ) = _
    rw [ih]; abel

def reader (root : I) (xs : List I) : PhaseQuotient I B →+ B :=
  QuotientAddGroup.lift _ (walk root root xs) (by
    rintro c ⟨φ,rfl⟩
    exact (walk_gradient φ root root xs).trans (sub_self _))

def fan (root current : I) : List I → (PhaseQuotient I B →+ B)
  | [] => 0
  | next :: tail => triangleReader root current next + fan root next tail

theorem walk_fan (c : Cochain I B) (root current : I) (xs : List I) :
    walk root current xs c = c.val current root + fan root current xs (phaseClass c) := by
  induction xs generalizing current with
  | nil => simp [walk,edge,fan]
  | cons next tail ih =>
    change c.val current next + walk root next tail c = c.val current root +
      (triangle root current next c + fan root next tail (phaseClass c))
    rw [ih,skew c current root]
    dsimp [triangle]
    abel

theorem reader_fan (q : PhaseQuotient I B) (root : I) (xs : List I) :
    reader root xs q = fan root root xs q := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  change walk root root xs c = _
  rw [walk_fan,diagonal,zero_add]
  rfl

/-- Products of actual unit edge phases, before any quotient or fan. -/
def edgeProduct (c : Cochain I Phase) (root current : I) : List I → ℂ
  | [] => UniformResponse.phaseExp (c.val current root)
  | next :: tail => UniformResponse.phaseExp (c.val current next) * edgeProduct c root next tail

theorem phase_walk (c : Cochain I Phase) (root current : I) (xs : List I) :
    UniformResponse.phaseExp (walk root current xs c) = edgeProduct c root current xs := by
  induction xs generalizing current with
  | nil => rfl
  | cons next tail ih =>
    change UniformResponse.phaseExp (c.val current next + walk root next tail c) = _
    rw [UniformResponse.phaseExp_add,ih]; rfl

def triangleProduct (q : PhaseQuotient I Phase) (root current : I) : List I → ℂ
  | [] => 1
  | next :: tail => UniformResponse.phaseExp (triangleReader root current next q) *
      triangleProduct q root next tail

theorem phase_fan (q : PhaseQuotient I Phase) (root current : I) (xs : List I) :
    UniformResponse.phaseExp (fan root current xs q) = triangleProduct q root current xs := by
  induction xs generalizing current with
  | nil => simp [fan,triangleProduct,UniformResponse.phaseExp]
  | cons next tail ih =>
    change UniformResponse.phaseExp (triangleReader root current next q + fan root next tail q) = _
    rw [UniformResponse.phaseExp_add,ih]; rfl

theorem loop_factorization (c : Cochain I Phase) (root : I) (xs : List I) :
    edgeProduct c root root xs = triangleProduct (phaseClass c) root root xs := by
  rw [←phase_walk,walk_fan,diagonal,zero_add,phase_fan]

theorem all_loops_rephasing (c : Cochain I B) (φ : I → B) (root : I) (xs : List I) :
    walk root root xs (c + gradient φ) = walk root root xs c := by
  rw [map_add,walk_gradient,sub_self,add_zero]

def valid (root current : I) : List I → Prop
  | [] => current ≠ root
  | next :: tail => current ≠ next ∧ valid root next tail

def matrixProduct (M : Matrix I I ℂ) (root current : I) : List I → ℂ
  | [] => M current root
  | next :: tail => M current next * matrixProduct M root next tail

theorem physical_edges [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (root current : I) (xs : List I) (h : valid root current xs) :
    matrixProduct (UniformResponse.response c d) root current xs = edgeProduct c root current xs := by
  induction xs generalizing current with
  | nil => exact UniformResponse.response_offdiagonal c d h
  | cons next tail ih =>
    change UniformResponse.response c d current next * matrixProduct _ root next tail = _
    rw [UniformResponse.response_offdiagonal c d h.1,ih next h.2]
    rfl

theorem physical_loop_factorization [DecidableEq I] (c : Cochain I Phase) (d : I → ℝ)
    (root : I) (xs : List I) (h : valid root root xs) :
    matrixProduct (UniformResponse.response c d) root root xs =
      triangleProduct (phaseClass c) root root xs := by
  rw [physical_edges c d root root xs h,loop_factorization]

end
end PrimitiveStanding.LoopReaders
