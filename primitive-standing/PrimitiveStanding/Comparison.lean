import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-! Exact complete-comparison cochains, with arbitrary support on arbitrary sets.
Source: 22877229, PDF pp. 8–9. Completeness is an explicit domain restriction:
there is an edge for every ordered pair. No sparse-graph conclusion is asserted. -/
namespace PrimitiveStanding

universe u v
variable (I : Type u) (B : Type v) [AddCommGroup B]

/-- The independently declared direct incidence, before any cochain or count.
Completeness is an explicit additional substantive hypothesis. -/
structure DirectComparison (I : Type u) where
  edge : I → I → Prop
  loopless : ∀ i, ¬edge i i
  symmetric : Symmetric edge

def DirectComparison.Complete (d : DirectComparison I) : Prop :=
  ∀ i j, i ≠ j → d.edge i j

theorem DirectComparison.complete_normal_form (d : DirectComparison I) (h : d.Complete) :
    ∀ i j, d.edge i j ↔ i ≠ j := by
  intro i j
  constructor
  · intro he hij; subst j; exact d.loopless i he
  · exact h i j

/-- The complete simple normal form used by the cochain construction below.
Its use in a physical domain requires `d.Complete`, not an AASC inference. -/
def completeComparison (I : Type u) : DirectComparison I where
  edge i j := i ≠ j
  loopless _ := not_not_intro rfl
  symmetric := fun _ _ h => Ne.symm h

theorem completeComparison_complete : (completeComparison I).Complete := fun _ _ h => h

/-- Actual skew cochains; no finiteness or finite-support requirement. -/
def cochains : AddSubgroup (I → I → B) where
  carrier := {c | (∀ i, c i i = 0) ∧ ∀ i j, c i j = -c j i}
  zero_mem' := by simp
  add_mem' := by
    rintro c d ⟨hc, sc⟩ ⟨hd, sd⟩
    exact ⟨by intro i; simp [hc, hd], by intro i j; simp [sc i j, sd i j, add_comm]⟩
  neg_mem' := by
    rintro c ⟨hc, sc⟩
    exact ⟨by intro i; simp [hc], by intro i j; simpa using congrArg Neg.neg (sc i j)⟩

abbrev Cochain := cochains I B

variable {I B}
@[simp] theorem diagonal (c : Cochain I B) (i : I) : c.val i i = 0 := c.property.1 i
theorem skew (c : Cochain I B) (i j : I) : c.val i j = -c.val j i := c.property.2 i j

/-- The actual vertex-local rephasing map. -/
def gradient : (I → B) →+ Cochain I B where
  toFun φ := ⟨fun i j => φ j - φ i, by constructor; intro i; simp; intro i j; simp⟩
  map_zero' := by apply Subtype.ext; funext i j; simp
  map_add' φ ψ := by apply Subtype.ext; funext i j; dsimp; abel

/-- Edge data modulo the image of vertex rephasing, as an additive quotient. -/
abbrev PhaseQuotient (I : Type u) (B : Type v) [AddCommGroup B] :=
  Cochain I B ⧸ (gradient (I := I) (B := B)).range

def phaseClass : Cochain I B →+ PhaseQuotient I B := QuotientAddGroup.mk' _

/-- Oriented triangle response, before passing to the quotient. -/
def triangle (a b c : I) : Cochain I B →+ B where
  toFun x := x.val a b + x.val b c + x.val c a
  map_zero' := by simp
  map_add' x y := by dsimp; abel

@[simp] theorem triangle_gradient (φ : I → B) (a b c : I) :
    triangle a b c (gradient φ) = 0 := by dsimp [triangle, gradient]; abel

/-- A reader of the actual rephasing quotient, rather than a stored rank label. -/
def triangleReader (a b c : I) : PhaseQuotient I B →+ B :=
  QuotientAddGroup.lift _ (triangle a b c) (by
    rintro x ⟨φ, rfl⟩
    exact triangle_gradient φ a b c)

@[simp] theorem triangleReader_class (x : Cochain I B) (a b c : I) :
    triangleReader a b c (phaseClass x) = triangle a b c x := rfl

theorem triangle_eq_zero_of_repeat (x : Cochain I B) (a b c : I)
    (h : a = b ∨ b = c ∨ a = c) : triangle a b c x = 0 := by
  rcases h with h | h | h
  · subst b; simp [triangle, skew x c a]
  · subst c; simp [triangle, skew x b a]
  · subst c; simp [triangle, skew x b a]

/-- Star gauging proves triangle detection. The temporary root is proof-local. -/
theorem class_eq_zero_iff_triangles (x : Cochain I B) :
    phaseClass x = 0 ↔ ∀ a b c, triangle a b c x = 0 := by
  constructor
  · intro h a b c
    simpa using congrArg (triangleReader a b c) h
  · intro h
    have mem : x ∈ (gradient (I := I) (B := B)).range := by
      classical
      by_cases hi : Nonempty I
      · obtain ⟨o⟩ := hi
        refine ⟨fun i => x.val o i, ?_⟩
        apply Subtype.ext
        funext i j
        have ht := h o i j
        change x.val o j - x.val o i = x.val i j
        change x.val o i + x.val i j + x.val j o = 0 at ht
        calc
          x.val o j - x.val o i =
              (x.val o i + x.val i j + x.val j o) + x.val o j - x.val o i := by rw [ht]; abel
          _ = x.val i j := by rw [skew x j o]; abel
      · refine ⟨fun _ => 0, ?_⟩
        apply Subtype.ext
        funext i j
        exact (hi ⟨i⟩).elim
    exact (QuotientAddGroup.eq_zero_iff _).mpr mem

theorem quotient_eq_zero_iff_triangles (q : PhaseQuotient I B) :
    q = 0 ↔ ∀ a b c, triangleReader a b c q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  exact class_eq_zero_iff_triangles x

theorem triangleReader_injective :
    Function.Injective (fun q : PhaseQuotient I B => fun a b c => triangleReader a b c q) := by
  intro q r h
  apply sub_eq_zero.mp
  apply (quotient_eq_zero_iff_triangles (q - r)).mpr
  intro a b c
  simpa using sub_eq_zero.mpr (congrFun (congrFun (congrFun h a) b) c)

/-- Restriction is a genuine operation on cochains and quotient classes. -/
def pullback (f : J → I) : Cochain I B →+ Cochain J B where
  toFun x := ⟨fun i j => x.val (f i) (f j),
    ⟨fun i => diagonal x (f i), fun i j => skew x (f i) (f j)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrict (f : J → I) : PhaseQuotient I B →+ PhaseQuotient J B :=
  QuotientAddGroup.lift _ ((phaseClass (I := J) (B := B)).comp (pullback f)) (by
    rintro x ⟨φ, rfl⟩
    change phaseClass (pullback f (gradient φ)) = 0
    apply (class_eq_zero_iff_triangles _).mpr
    intro a b c
    dsimp [triangle, pullback, gradient]
    abel)

@[simp] theorem reader_restrict (q : PhaseQuotient I B) (f : J → I) (a b c : J) :
    triangleReader a b c (restrict f q) = triangleReader (f a) (f b) (f c) q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  rfl

/-- Reversal-sensitive liveness is not ordinary nonzero holonomy. -/
def Live (q : PhaseQuotient I B) : Prop := q + q ≠ 0

def LiveOn (q : PhaseQuotient I B) (S : Set I) : Prop := Live (restrict (fun x : S => x.val) q)

theorem live_iff_triangle (q : PhaseQuotient I B) :
    Live q ↔ ∃ a b c, triangleReader a b c q + triangleReader a b c q ≠ 0 := by
  classical
  have h := not_congr (quotient_eq_zero_iff_triangles (I := I) (B := B) (q + q))
  simpa only [Live, map_add, not_forall] using h

/-- Tetrahedral identity: the source's full-union coverage engine. -/
theorem tetrahedral (q : PhaseQuotient I B) (v a b c : I) :
    triangleReader a b c q = triangleReader v b c q - triangleReader v a c q +
      triangleReader v a b q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  change triangle a b c x = triangle v b c x - triangle v a c x + triangle v a b x
  dsimp [triangle]
  rw [skew x c a, skew x b v, skew x c v]
  abel

end PrimitiveStanding
