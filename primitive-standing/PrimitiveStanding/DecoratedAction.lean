import PrimitiveStanding.Transport
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! §5, DOI 22877229 p.20: independently fixed decorations use their
actual preserving group. In particular the orientation coordinate of a
triangle is permutation parity relative to a fixed chart. Matching parity
is proved equivalent to one alternating-group orbit; it is not defined
as orbit membership. Companion decorated-action-source-contract consulted.
Read-only reference: AASC/Core/RoleOccupancyAction.lean. -/
namespace PrimitiveStanding.DecoratedAction
noncomputable section
universe u v
open Equiv Equiv.Perm

def preserving {R : Type u} {D : Type v} (d : R → D) : Subgroup (Perm R) where
  carrier := {σ | ∀ r, d (σ r) = d r}
  one_mem' := fun _ => rfl
  mul_mem' hσ hτ r := (hσ _).trans (hτ r)
  inv_mem' {σ} h r := by simpa using (h (σ⁻¹ r)).symm

theorem rigid_decoration {R : Type u} {D : Type v} (d : R → D)
    (hd : Function.Injective d) (σ : preserving d) : (σ : Perm R) = 1 := by
  ext r
  exact hd (σ.property r)

/-- An independently fixed orientation chart; the sign of a listing is
the usual alternating orientation. This does not refer to role assignments. -/
def orientation {X : Type u} (chart : X ≃ Fin 3) (a : Fin 3 ≃ X) : ℤˣ :=
  sign (a.trans chart)

theorem orientation_precompose {X : Type u} (chart : X ≃ Fin 3)
    (a : Fin 3 ≃ X) (σ : Perm (Fin 3)) :
    orientation chart (σ.trans a) = orientation chart a * sign σ := by
  exact sign_trans σ (a.trans chart)

theorem matching_orientation_orbit {X : Type u} (chart : X ≃ Fin 3)
    (a b : Fin 3 ≃ X) :
    orientation chart a = orientation chart b ↔
      ∃ σ : alternatingGroup (Fin 3), ∀ r, a ((σ : Perm (Fin 3)) r) = b r := by
  constructor
  · intro h
    let σ : Perm (Fin 3) := b.trans a.symm
    have he : σ.trans a = b := by ext r; exact a.apply_symm_apply _
    have hs : sign σ = 1 := by
      have hp := orientation_precompose chart a σ
      rw [he,←h] at hp
      exact mul_left_cancel (hp.symm.trans (mul_one _).symm)
    exact ⟨⟨σ,mem_alternatingGroup.mpr hs⟩,fun r => a.apply_symm_apply _⟩
  · rintro ⟨σ,hσ⟩
    have he : (σ : Perm (Fin 3)).trans a = b := by ext r; exact hσ r
    rw [←he,orientation_precompose,mem_alternatingGroup.mp σ.property,mul_one]

theorem cyclic_matching {X : Type u} (chart : X ≃ Fin 3) (a : Fin 3 ≃ X) :
    orientation chart ((finRotate 3).trans a) = orientation chart a := by
  rw [orientation_precompose,
    mem_alternatingGroup.mp (finRotate_bit1_mem_alternatingGroup (n := 1)),mul_one]

theorem reflection_mismatching {X : Type u} (chart : X ≃ Fin 3) (a : Fin 3 ≃ X) :
    orientation chart ((swap (0 : Fin 3) 1).trans a) ≠ orientation chart a := by
  rw [orientation_precompose,sign_swap (by decide)]
  intro h
  have hh : (-1 : ℤˣ) = 1 := mul_left_cancel (h.trans (mul_one _).symm)
  exact (by decide : (-1 : ℤˣ) ≠ 1) hh

/-- The actual group preserving a fixed triangle orientation, tested on
every listing rather than postulated as a group label. -/
def orientationPreserving : Subgroup (Perm (Fin 3)) where
  carrier := {σ | ∀ a : Perm (Fin 3), orientation (Equiv.refl _) (σ.trans a) =
    orientation (Equiv.refl _) a}
  one_mem' a := rfl
  mul_mem' {σ τ} hσ hτ a := by
    change orientation (Equiv.refl _) ((τ.trans σ).trans a) = _
    exact (hτ (σ.trans a)).trans (hσ a)
  inv_mem' {σ} h a := by
    have he := h (σ.symm.trans a)
    have hi : σ.trans (σ.symm.trans a) = a := by ext r; simp
    rw [hi] at he
    exact he.symm

theorem orientationPreserving_eq : orientationPreserving = alternatingGroup (Fin 3) := by
  apply Subgroup.ext
  intro σ
  change (∀ a : Perm (Fin 3), orientation (Equiv.refl _) (σ.trans a) =
    orientation (Equiv.refl _) a) ↔ _
  rw [mem_alternatingGroup]
  constructor
  · intro h
    simpa [orientation] using h (Equiv.refl _)
  · intro h a
    rw [orientation_precompose,h,mul_one]

/-- The oriented-triangle action is on the actual triangle readers too. -/
theorem cyclic_reader {B : Type v} [AddCommGroup B] (q : PhaseQuotient (Fin 3) B) :
    triangleReader 1 2 0 q = triangleReader 0 1 2 q := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin 3) (B := B)).range q
  change c.val 1 2 + c.val 2 0 + c.val 0 1 = c.val 0 1 + c.val 1 2 + c.val 2 0
  abel

theorem reflection_reader {B : Type v} [AddCommGroup B] (q : PhaseQuotient (Fin 3) B) :
    triangleReader 1 0 2 q = -triangleReader 0 1 2 q := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin 3) (B := B)).range q
  change c.val 1 0 + c.val 0 2 + c.val 2 1 = -(c.val 0 1 + c.val 1 2 + c.val 2 0)
  rw [skew c 1 0,skew c 0 2,skew c 2 1]
  abel
end
end PrimitiveStanding.DecoratedAction
