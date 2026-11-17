import PrimitiveStanding.PhaseWitness
import PrimitiveStanding.Transport
import PrimitiveStanding.TriangleCoordinate
import PrimitiveStanding.GroundedAuthority
import PrimitiveStanding.ReaderDescent

namespace PrimitiveStanding.Tests

/-- A sparse four-cycle fails the explicit complete-direct-comparison premise. -/
def sparseFourCycle : DirectComparison (Fin 4) where
  edge i j := i + 1 = j ∨ j + 1 = i
  loopless := by decide
  symmetric := by intro i j h; exact h.symm

theorem sparse_cycle_not_complete : ¬sparseFourCycle.Complete := by
  intro h
  have missing : ¬sparseFourCycle.edge 0 2 := by
    change ¬((0 : Fin 4) + 1 = 2 ∨ (2 : Fin 4) + 1 = 0)
    decide
  exact missing (h 0 2 (by decide))

theorem no_small_capacity {n : ℕ} (hn : n < 3) (B : Type*) [AddCommGroup B] :
    ¬Capacity (Fin n) B := by
  intro h
  obtain ⟨_,f,hf⟩ := capacity_iff.mp h
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

example : ¬Capacity (Fin 0) Phase := no_small_capacity (by decide) Phase
example : ¬Capacity (Fin 1) Phase := no_small_capacity (by decide) Phase
example : ¬Capacity (Fin 2) Phase := no_small_capacity (by decide) Phase
example : Live phaseWitness := phaseWitness_live
example : MinimalLive phaseWitness := phaseWitness_minimal
theorem phase_complete_comparison :
    ∃ a : ComparisonAssignment phaseWitness,
      ∀ x, ComparisonLiveUnion phaseWitness x → ∃ i, a.occupant i = x :=
  (complete_comparison_iff_three phaseWitness phaseWitness_live).mpr ⟨Equiv.refl _⟩
example : ¬Live (0 : PhaseQuotient (Fin 3) Phase) := by simp [Live]

noncomputable def fourWitness : PhaseQuotient (Fin 4) Phase :=
  phaseClass (singleEdge (0 : Fin 4) 1 (by decide) quarterTurn)

theorem four_live : Live fourWitness := by
  apply (live_iff_triangle _).mpr
  refine ⟨0,1,2,?_⟩
  simpa only [fourWitness,triangleReader_class,
    singleEdge_triangle (a := (0 : Fin 4)) (b := 1) (c := 2) (by decide)]
    using quarterTurn_reversal_sensitive

theorem four_full_union : ∀ x, ComparisonLiveUnion fourWitness x :=
  comparison_live_union_full fourWitness four_live

theorem four_not_complete (a : ComparisonAssignment fourWitness) :
    ¬(∀ x, ComparisonLiveUnion fourWitness x → ∃ i, a.occupant i = x) := by
  intro h
  obtain ⟨e⟩ := complete_comparison_assignment_three fourWitness four_live a h
  have hc := Fintype.card_congr e
  norm_num at hc

example (q : PhaseQuotient ℕ Phase) : ¬MinimalLive q := no_infinite_minimal_live q
example (e : Equiv.Perm (Fin 4)) : Live (restrict e fourWitness) :=
  (live_relabel e fourWitness).mpr four_live
example (x : Cochain (Fin 4) Phase) (φ : Fin 4 → Phase) :
    phaseClass (x + gradient φ) = phaseClass x := rephasing_class x φ

/-- Nonzero two-torsion holonomy is a negative test for identifying all
nonzero phases with CP-sensitive uses. -/
noncomputable def halfTurn : Phase := ((1 / 2 : ℝ) : Phase)
theorem halfTurn_nonzero : halfTurn ≠ 0 := by
  have h := AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    (a := (1 / 2 : ℝ)) (by norm_num)
  simpa [halfTurn] using h
theorem halfTurn_reversal_fixed : halfTurn + halfTurn = 0 := by
  rw [halfTurn, ← AddCircle.coe_add]
  norm_num

theorem incompatible_reader_no_descent :
    ¬∃ h : ReaderDescent.Admitted (fun (_ : Unit) (_ : Bool) => True) → Bool,
      ReaderDescent.Conserves (fun (_ : Unit) (_ : Bool) => True) id h := by
  intro h
  have hf := (ReaderDescent.descent_iff_fibre_constant
    (fun (_ : Unit) (_ : Bool) => True) id).mp h
  have bad : true = false := hf () true false trivial trivial
  cases bad

theorem no_ungrounded_empty_derivation (b : Bool) :
    ¬GroundedAuthority.Derives (∅ : Set (GroundedAuthority.Rule Bool)) ∅ b := by
  intro h
  cases h with
  | ground hb => exact hb
  | rule _ hr _ => exact hr

def ungroundedRule : GroundedAuthority.Rule Bool := ⟨∅,true⟩
theorem ungrounded_rule_changes_closure :
    GroundedAuthority.Derives {ungroundedRule} ∅ true := by
  apply GroundedAuthority.Derives.rule ungroundedRule (by simp)
  simp [ungroundedRule]

end PrimitiveStanding.Tests
