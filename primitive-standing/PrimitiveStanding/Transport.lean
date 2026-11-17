import PrimitiveStanding.Supports

namespace PrimitiveStanding
universe u v w
variable {I : Type u} {J : Type w} {B : Type v} [AddCommGroup B]

theorem rephasing_class (x : Cochain I B) (φ : I → B) :
    phaseClass (x + gradient φ) = phaseClass x := by
  apply triangleReader_injective
  funext a b c
  simp only [triangleReader_class,map_add,triangle_gradient,add_zero]

/-- Actual quotient transport along occurrence bijections. -/
theorem live_relabel (e : J ≃ I) (q : PhaseQuotient I B) :
    Live (restrict e q) ↔ Live q := by
  constructor
  · intro h
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp h
    exact (live_iff_triangle _).mpr ⟨e a,e b,e c,by simpa only [reader_restrict] using ht⟩
  · intro h
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle _).mp h
    exact (live_iff_triangle _).mpr ⟨e.symm a,e.symm b,e.symm c,by simpa only [reader_restrict,e.apply_symm_apply] using ht⟩

/-- Homogeneous role renaming acts transitively on bijections while the
occupant object is held fixed. This does not assert a physical mass stabilizer. -/
theorem bijection_role_orbit {R X : Type u} (a b : R ≃ X) :
    ∃ σ : Equiv.Perm R, ∀ r, a (σ r) = b r := by
  exact ⟨b.trans a.symm,fun r => a.apply_symm_apply (b r)⟩

end PrimitiveStanding
