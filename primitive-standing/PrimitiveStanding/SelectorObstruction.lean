import PrimitiveStanding.Transport
import PrimitiveStanding.Capacity

/-! Proposition 3.10's integral four-cycle counterexample. This is a
complete-comparison carrier with zero-valued diagonal edges, not a sparse
comparison graph. Its cyclic symmetry fixes no three-position subset. -/
namespace PrimitiveStanding.SelectorObstruction
noncomputable section

def cycle : Cochain (Fin 4) ℤ :=
  ⟨![![0,1,0,-1],![-1,0,1,0],![0,-1,0,1],![1,0,-1,0]],by
    constructor
    · intro i; fin_cases i <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num⟩

def rotate : Equiv.Perm (Fin 4) := Equiv.addRight 1
def witness : PhaseQuotient (Fin 4) ℤ := phaseClass cycle

theorem witness_live : Live witness := by
  apply (live_iff_triangle _).mpr
  refine ⟨0,1,2,?_⟩
  decide +kernel

theorem rotation_fixed : restrict rotate witness = witness := by
  apply triangleReader_injective
  funext i j k
  simp only [reader_restrict,witness,triangleReader_class]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem no_fixed_triangle (S : Set (Fin 4)) (hc : Nat.card S = 3)
    (hi : ∀ i, i ∈ S ↔ rotate i ∈ S) : False := by
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  norm_num [rotate,Equiv.addRight] at h0 h1 h2
  by_cases h : (0 : Fin 4) ∈ S
  · have ha : (1 : Fin 4) ∈ S := h0.mp h
    have hb : (2 : Fin 4) ∈ S := h1.mp ha
    have hd : (3 : Fin 4) ∈ S := h2.mp hb
    have hs : S = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i; fin_cases i <;> assumption
    rw [hs] at hc
    norm_num at hc
  · have ha : (1 : Fin 4) ∉ S := mt h0.mpr h
    have hb : (2 : Fin 4) ∉ S := mt h1.mpr ha
    have hd : (3 : Fin 4) ∉ S := mt h2.mpr hb
    have hs : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i; fin_cases i <;> assumption
    rw [hs] at hc
    norm_num at hc

abbrev Selector := ∀ q : PhaseQuotient (Fin 4) ℤ, Live q → {S : Set (Fin 4) // Nat.card S = 3}

def Equivariant (s : Selector) : Prop :=
  ∀ q h (e : Equiv.Perm (Fin 4)),
    (s (restrict e q) ((live_relabel e q).mpr h)).val = e ⁻¹' (s q h).val

/-- Rejects even the weaker demand of selecting any three-element subset;
selecting a live triangle in every carrier is consequently impossible. -/
theorem no_equivariant_selector (s : Selector) : ¬Equivariant s := by
  intro h
  have he := h witness witness_live rotate
  simp only [rotation_fixed] at he
  apply no_fixed_triangle (s witness witness_live).val (s witness witness_live).property
  intro i
  exact Set.ext_iff.mp he i

end
end PrimitiveStanding.SelectorObstruction
