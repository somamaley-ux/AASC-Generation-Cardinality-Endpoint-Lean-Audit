import PrimitiveStanding.RealRank
import Mathlib.Algebra.BigOperators.Intervals

/-! §5, DOI 22877229 p.21: the all-n complete-graph rank formula.
Coordinates are actual non-tree edges after gauging the root star.
The equivalence works for every additive coefficient group, including ℤ;
the real dimension is then computed from this same quotient. Companion
all-n-rank-source-contract.json and Comparison source consulted. -/
namespace PrimitiveStanding.CompleteRank
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 20000
local instance realAdd (n : ℕ) : AddCommMonoid (PhaseQuotient (Fin n) ℝ) :=
  (QuotientAddGroup.Quotient.addCommGroup (gradient (I := Fin n) (B := ℝ)).range).toAddCommMonoid
local instance realModule (n : ℕ) : Module ℝ (PhaseQuotient (Fin n) ℝ) :=
  RealRank.quotientModule (Fin n)
universe v
variable (B : Type v) [AddCommGroup B]

/-- Strict upper-triangle edges, independently of the quotient. -/
abbrev Edge (n : ℕ) := Σ j : Fin n, Fin j.val

def edgeCoordinates (n : ℕ) : Cochain (Fin n) B →+ (Edge n → B) where
  toFun c e := c.val ⟨e.2.val, lt_trans e.2.isLt e.1.isLt⟩ e.1
  map_zero' := rfl
  map_add' _ _ := rfl

def fromEdges (n : ℕ) (x : Edge n → B) : Cochain (Fin n) B :=
  ⟨fun i j => if h : i.val < j.val then x ⟨j,⟨i.val,h⟩⟩
    else if h' : j.val < i.val then -x ⟨i,⟨j.val,h'⟩⟩ else 0, by
    constructor
    · intro i; simp
    · intro i j
      by_cases h : i.val < j.val
      · simp [h,not_lt.mpr (le_of_lt h)]
      · by_cases h' : j.val < i.val
        · simp [h,h']
        · simp [h,h']⟩

def edgeEquiv (n : ℕ) : Cochain (Fin n) B ≃+ (Edge n → B) where
  __ := edgeCoordinates B n
  invFun := fromEdges B n
  left_inv c := by
    apply Subtype.ext
    funext i j
    dsimp [fromEdges,edgeCoordinates]
    split_ifs with h h'
    · rfl
    · exact (skew c i j).symm
    · have he : i = j := Fin.ext (by omega)
      subst j
      exact (diagonal c i).symm
  right_inv x := by
    funext e
    dsimp [edgeCoordinates,fromEdges]
    rw [if_pos e.2.isLt]

def starCoordinates (n : ℕ) : PhaseQuotient (Fin (n+1)) B →+ Cochain (Fin n) B where
  toFun q := ⟨fun i j => triangleReader 0 i.succ j.succ q, by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin (n+1)) (B := B)).range q
    constructor
    · intro i
      change c.val 0 i.succ + c.val i.succ i.succ + c.val i.succ 0 = 0
      rw [diagonal,skew c i.succ 0]; abel
    · intro i j
      change c.val 0 i.succ + c.val i.succ j.succ + c.val j.succ 0 =
        -(c.val 0 j.succ + c.val j.succ i.succ + c.val i.succ 0)
      rw [skew c j.succ 0,skew c i.succ 0,skew c j.succ i.succ]
      abel⟩
  map_zero' := by apply Subtype.ext; funext i j; exact map_zero _
  map_add' q r := by apply Subtype.ext; funext i j; exact map_add _ q r

def extendStar (n : ℕ) (c : Cochain (Fin n) B) : Cochain (Fin (n+1)) B :=
  ⟨fun i j => Fin.cases 0 (fun a => Fin.cases 0 (fun b => c.val a b) j) i, by
    constructor
    · intro i; refine Fin.cases ?_ (fun a => ?_) i <;> simp [diagonal]
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases ?_ (fun b => ?_) j <;> simp
      · refine Fin.cases ?_ (fun b => ?_) j
        · simp
        · exact skew c a b⟩

def starEquiv (n : ℕ) : PhaseQuotient (Fin (n+1)) B ≃+ Cochain (Fin n) B where
  __ := starCoordinates B n
  invFun c := phaseClass (extendStar B n c)
  left_inv q := by
    apply triangleReader_injective
    funext a b c
    change triangleReader a b c (phaseClass (extendStar B n (starCoordinates B n q))) =
      triangleReader a b c q
    rw [tetrahedral _ 0 a b c,tetrahedral q 0 a b c]
    have h (i j : Fin (n+1)) : triangleReader 0 i j
        (phaseClass (extendStar B n (starCoordinates B n q))) = triangleReader 0 i j q := by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin (n+1)) (B := B)).range q
      refine Fin.cases ?_ (fun i' => ?_) i
      · change triangle 0 0 j (extendStar B n (starCoordinates B n (phaseClass x))) = triangle 0 0 j x
        rw [triangle_eq_zero_of_repeat _ _ _ _ (Or.inl rfl),
          triangle_eq_zero_of_repeat _ _ _ _ (Or.inl rfl)]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · change triangle 0 i'.succ 0 (extendStar B n (starCoordinates B n (phaseClass x))) = triangle 0 i'.succ 0 x
          rw [triangle_eq_zero_of_repeat _ _ _ _ (Or.inr (Or.inr rfl)),
            triangle_eq_zero_of_repeat _ _ _ _ (Or.inr (Or.inr rfl))]
        · change triangle 0 i'.succ j'.succ (extendStar B n (starCoordinates B n (phaseClass x))) = triangle 0 i'.succ j'.succ x
          simp [triangle,extendStar,starCoordinates,triangleReader,phaseClass]
    rw [h b c,h a c,h a b]
  right_inv c := by
    apply Subtype.ext
    funext i j
    simp [starCoordinates,extendStar,triangle]

def coordinates (n : ℕ) : PhaseQuotient (Fin (n+1)) B ≃+ (Edge n → B) :=
  (starEquiv B n).trans (edgeEquiv B n)

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ x : Fin n, (fun k : ℕ => k) x.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) n,Finset.sum_range_id,Nat.choose_two_right]

def realCoordinates (n : ℕ) : PhaseQuotient (Fin (n+1)) ℝ ≃ₗ[ℝ] (Edge n → ℝ) where
  __ := coordinates ℝ n
  map_smul' a q := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective
      (gradient (I := Fin (n+1)) (B := ℝ)).range q
    funext e
    change a*c.val 0 _ + a*c.val _ _ + a*c.val _ 0 = a*(c.val 0 _ + c.val _ _ + c.val _ 0)
    ring

/-- Free integral coordinates on exactly the non-tree edges. -/
def integralCoordinates (n : ℕ) : PhaseQuotient (Fin (n+1)) ℤ ≃+ (Edge n → ℤ) :=
  coordinates ℤ n

def integralLinearCoordinates (n : ℕ) : PhaseQuotient (Fin (n+1)) ℤ ≃ₗ[ℤ] (Edge n → ℤ) :=
  (integralCoordinates n).toIntLinearEquiv

def integralBasis (n : ℕ) : Module.Basis (Edge n) ℤ (PhaseQuotient (Fin (n+1)) ℤ) :=
  (Pi.basisFun ℤ (Edge n)).map (integralLinearCoordinates n).symm

theorem integral_free_rank (n : ℕ) :
    Module.finrank ℤ (PhaseQuotient (Fin (n+1)) ℤ) = n.choose 2 := by
  calc
    _ = Module.finrank ℤ (Edge n → ℤ) := (integralLinearCoordinates n).finrank_eq
    _ = Fintype.card (Edge n) := Module.finrank_fintype_fun_eq_card ℤ
    _ = n.choose 2 := edge_card n

/-- The positive-n version uses the original n positions, without an
extra root position being added to the graph. -/
def positiveCoordinates (n : ℕ) (hn : 1 ≤ n) :
    PhaseQuotient (Fin n) B ≃+ (Edge (n-1) → B) :=
  (RealRank.quotientCongr B (Equiv.cast (congrArg Fin (by omega : n = n-1+1)))).trans
    (coordinates B (n-1))

theorem finrank_succ (n : ℕ) : Module.finrank ℝ (RealRank.Space (Fin (n+1))) = n.choose 2 := by
  calc
    _ = Module.finrank ℝ (Edge n → ℝ) := (realCoordinates n).finrank_eq
    _ = Fintype.card (Edge n) := Module.finrank_fintype_fun_eq_card ℝ
    _ = n.choose 2 := edge_card n

theorem finrank (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (RealRank.Space (Fin n)) = (n-1)*(n-2)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [finrank_succ,Nat.choose_two_right]
  congr 2

theorem cycle_rank_formula (n : ℕ) (hn : 1 ≤ n) :
    n.choose 2 - (n-1) = (n-1)*(n-2)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_sub_one,
    Nat.add_sub_cancel_left,Nat.choose_two_right]
  congr 2

/-- Both expressions printed in the manuscript, for the actual real
cochain/gradient quotient on every nonempty finite complete graph. -/
theorem finrank_complete (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (RealRank.Space (Fin n)) = n.choose 2 - (n-1) ∧
    Module.finrank ℝ (RealRank.Space (Fin n)) = (n-1)*(n-2)/2 := by
  exact ⟨(finrank n hn).trans (cycle_rank_formula n hn).symm,finrank n hn⟩

theorem integral_finrank_complete (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℤ (PhaseQuotient (Fin n) ℤ) = n.choose 2 - (n-1) ∧
    Module.finrank ℤ (PhaseQuotient (Fin n) ℤ) = (n-1)*(n-2)/2 := by
  have hr : Module.finrank ℤ (PhaseQuotient (Fin n) ℤ) = (n-1)*(n-2)/2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [integral_free_rank,Nat.choose_two_right]
    congr 2
  exact ⟨hr.trans (cycle_rank_formula n hn).symm,hr⟩

def coordinatesFinite (I : Type*) [Fintype I] [Nonempty I] :
    PhaseQuotient I B ≃+ (Edge (Fintype.card I-1) → B) :=
  (RealRank.quotientCongr B (Fintype.equivFin I)).trans
    (positiveCoordinates B (Fintype.card I) (Nat.succ_le_of_lt Fintype.card_pos))

end
end PrimitiveStanding.CompleteRank
