import PrimitiveStanding.Capacity

/-! PDF p.21, Corollary 5.5. This construction follows the comparison
minimality theorem. It supplies an actual additive quotient isomorphism,
not an assumed rank field. It does not yet assert the P0 architecture theorem. -/
namespace PrimitiveStanding
universe v
variable (B : Type v) [AddCommGroup B]

theorem triangle_coordinate_detects (q : PhaseQuotient (Fin 3) B)
    (h : triangleReader 0 1 2 q = 0) : q = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin 3) (B := B)).range q
  change triangle 0 1 2 x = 0 at h
  have hn := congrArg Neg.neg h
  have h10 := skew x (1 : Fin 3) 0
  have h20 := skew x (2 : Fin 3) 0
  have h21 := skew x (2 : Fin 3) 1
  dsimp [triangle] at h hn
  simp only [h20,neg_add_rev,neg_neg,neg_zero] at h hn
  apply (class_eq_zero_iff_triangles x).mpr
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    dsimp [triangle] <;>
    simp only [diagonal,h10,h20,h21,zero_add,add_zero] <;>
    abel_nf at h hn ⊢ <;> first | exact h | exact hn

/-- The integral, real and phase-group quotient are all handled uniformly. -/
noncomputable def triangleCoordinate : PhaseQuotient (Fin 3) B ≃+ B :=
  AddEquiv.ofBijective (triangleReader 0 1 2) (by
    constructor
    · intro q r h
      apply sub_eq_zero.mp
      apply triangle_coordinate_detects B
      simpa using sub_eq_zero.mpr h
    · intro z
      refine ⟨phaseClass (singleEdge (0 : Fin 3) 1 (by decide) z),?_⟩
      exact singleEdge_triangle (by decide) z)

@[simp] theorem triangleCoordinate_apply (q : PhaseQuotient (Fin 3) B) :
    triangleCoordinate B q = triangleReader 0 1 2 q := rfl

end PrimitiveStanding
