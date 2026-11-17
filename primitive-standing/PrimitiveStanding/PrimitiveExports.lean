import PrimitiveStanding.ClosedOccupation
import PrimitiveStanding.ReaderDescent
import PrimitiveStanding.Transport

/-! Section 6: primitive standing, unchanged-work nonpromotion and
relational count descent. The statements are uniform over the open
adequacy extensions of JointArchitecture; see its documented semantics.
Nonempty receiving fibres and actual complete assignments are retained.
No downstream neutral-only, singlet, terminal-bearer or CSP count is
asserted. -/
namespace PrimitiveStanding.PrimitiveExports
open JointArchitecture ClosedOccupation
noncomputable section
universe u v w
variable (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
variable (extra : Additional.{u})
include licenses

def CapacityAdequate (I : Type u) : Prop := ∃ q : PhaseQuotient I Phase, Adequate K extra q

def Primitive (I : Type u) : Prop :=
  CapacityAdequate K extra I ∧
    ∀ S : Set I, S ⊂ Set.univ → ¬CapacityAdequate K extra S

theorem primitive_iff_three (I : Type u) : Primitive K extra I ↔ ThreePositions I := by
  classical
  constructor
  · rintro ⟨⟨q,hq⟩,hm⟩
    apply ((JointArchitecture.minimal_iff K licenses extra q).mp ?_).2
    exact ⟨hq,fun S hS hA => hm S hS ⟨_,hA⟩⟩
  · intro h3
    obtain ⟨e⟩ := h3
    let q := restrict e.symm phaseWitness
    have hq : Live q := (live_relabel e.symm phaseWitness).mpr phaseWitness_live
    refine ⟨⟨q,three_adequate K licenses extra q hq ⟨e⟩⟩,?_⟩
    intro S hS hA
    obtain ⟨r,hr⟩ := hA
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle r).mp hr.1
    have hd := live_reader_distinct r ht
    let f : Fin 3 → I := fun i => (tripleMap a b c i).val
    have hf : Function.Injective f := Subtype.val_injective.comp (tripleMap_injective hd)
    have hs := three_injective_surjective ⟨e⟩ f hf
    have heq : S = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨i,rfl⟩ := hs x
      exact (tripleMap a b c i).property
    exact hS.ne heq

theorem nonpromotion (I : Type u) (h : ¬ThreePositions I) : ¬Primitive K extra I :=
  fun hp => h ((primitive_iff_three K licenses extra I).mp hp)

theorem no_infinite_primitive (I : Type u) [Infinite I] : ¬Primitive K extra I := by
  apply nonpromotion K licenses extra I
  rintro ⟨e⟩
  letI : Finite I := Finite.of_equiv (Fin 3) e
  exact not_finite I

/- Work-equivalence means agreement on every adequate architecture,
including proper supports. It is not inferred from common notation. -/
omit licenses in
theorem work_equivalent (A B : Type u → Prop) (h : ∀ I, A I ↔ B I) (I : Type u) :
    (A I ∧ ∀ S : Set I, S ⊂ Set.univ → ¬A S) ↔
    (B I ∧ ∀ S : Set I, S ⊂ Set.univ → ¬B S) := by
  constructor
  · rintro ⟨ha,hm⟩
    exact ⟨(h I).mp ha,fun S hS hb => hm S hS ((h S).mpr hb)⟩
  · rintro ⟨hb,hm⟩
    exact ⟨(h I).mpr hb,fun S hS ha => hm S hS ((h S).mp ha)⟩

def primitiveCount (p : Completion K extra) : ℕ := Nat.card p.Carrier

theorem completion_count (p : Completion K extra) : primitiveCount K extra p = 3 :=
  three_positions_card (completion_three K licenses extra p)

theorem count_fibre_constant {E : Type w} (Z : E → Completion K extra → Prop) :
    ReaderDescent.FibreConstant Z (primitiveCount K extra) := by
  intro e p p' _ _
  rw [completion_count K licenses extra p,completion_count K licenses extra p']

theorem count_unique_descent {E : Type w} (Z : E → Completion K extra → Prop) :
    ∃! h : ReaderDescent.Admitted Z → ℕ,
      ReaderDescent.Conserves Z (primitiveCount K extra) h :=
  ReaderDescent.exists_unique_descent Z _ (count_fibre_constant K licenses extra Z)

theorem descended_count_three {E : Type w} (Z : E → Completion K extra → Prop)
    (h : ReaderDescent.Admitted Z → ℕ)
    (hc : ReaderDescent.Conserves Z (primitiveCount K extra) h) (e : ReaderDescent.Admitted Z) :
    h e = 3 := by
  obtain ⟨p,hp⟩ := e.property
  exact (hc e p hp).trans (completion_count K licenses extra p)

theorem physical_occupants_three {X : Type w} (p : Completion K extra)
    (occupant : p.Carrier → X) (hi : Function.Injective occupant) (covers : Function.Surjective occupant) :
    Nat.card X = 3 := by
  obtain ⟨e⟩ := completion_three K licenses extra p
  exact three_positions_card ⟨e.trans (Equiv.ofBijective occupant ⟨hi,covers⟩)⟩

end
end PrimitiveStanding.PrimitiveExports
