import PrimitiveStanding.Capacity
import Mathlib.Topology.Instances.AddCircle.Defs

/-! The additive phase circle is R/Z, exactly as in PDF p.8.
The quarter-turn witness matches the i loop response on PDF p.16. -/
namespace PrimitiveStanding

abbrev Phase := AddCircle (1 : ℝ)
noncomputable def quarterTurn : Phase := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))

theorem quarterTurn_reversal_sensitive : quarterTurn + quarterTurn ≠ 0 := by
  have h : quarterTurn + quarterTurn = ((1 / 2 : ℝ) : Phase) := by
    rw [quarterTurn, ← AddCircle.coe_add]
    norm_num
  rw [h]
  have hh := AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
    (a := (1 / 2 : ℝ)) (by norm_num)
  simpa using hh

noncomputable def phaseWitness : PhaseQuotient (Fin 3) Phase :=
  phaseClass (singleEdge (0 : Fin 3) 1 (by decide) quarterTurn)

theorem phaseWitness_live : Live phaseWitness := by
  apply (live_iff_triangle _).mpr
  refine ⟨0,1,2,?_⟩
  simpa only [phaseWitness,triangleReader_class,
      singleEdge_triangle (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)]
    using quarterTurn_reversal_sensitive

theorem phaseWitness_minimal : MinimalLive phaseWitness :=
  three_minimal_live phaseWitness phaseWitness_live ⟨Equiv.refl _⟩

/-- Nonvacuity of the actual phase-circle comparison model. This is not
a positive *physical* certificate; that additional receipt remains open. -/
theorem phase_circle_capacity : ReversalCapacity (Fin 3) Phase :=
  ⟨phaseWitness,phaseWitness_live⟩

end PrimitiveStanding
