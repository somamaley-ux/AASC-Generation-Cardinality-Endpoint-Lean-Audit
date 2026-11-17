import PrimitiveStanding.PhysicalSource

/-! A higher-arity joint compatibility regression. Every coordinate is a
coordinate of a valid physical point, while the combined packet has no
common cone because its mass and EFT answers are incompatible. -/
namespace PrimitiveStanding.JointTests
open Matrix PhysicalSource
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

def first (c : Cochain I Phase) : Point I := point c
def second (c : Cochain I Phase) : Point I := { point c with mu := 2 }

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem second_admitted (c : Cochain I Phase) : Admitted (second c) := by
  norm_num [second,point,Admitted]

def mixed (c : Cochain I Phase) : (PhysicalSource.diagram (I := I)).Values
  | .mass => PhysicalSource.values (second c) .mass
  | a => PhysicalSource.values (first c) a

omit [Nonempty I] in
theorem all_marginals_admitted (c : Cochain I Phase) (a : View) :
    ∃ p : Point I, Admitted p ∧ PhysicalSource.values p a = mixed c a := by
  cases a <;> first
  | exact ⟨first c,point_admitted c,rfl⟩
  | exact ⟨second c,second_admitted c,rfl⟩

theorem incompatible_joint (c : Cochain I Phase) :
    ¬Nonempty ((PhysicalSource.diagram (I := I)).Realization (mixed c)) := by
  apply SourceCone.Diagram.no_realization_of_mismatch _ _ Arrow.mass_gram
  intro h
  change some ((NeutralResponse.mass (I := L (I := I)) 2).conjTranspose *
    NeutralResponse.mass 2) = some (((1 : ℂ)^2) • NeutralResponse.response) at h
  rw [NeutralResponse.mass_response] at h
  have hM := Option.some.inj h
  let i : L (I := I) := .position (Classical.choice ‹Nonempty I›)
  have hi := congrArg Complex.re (congrFun (congrFun hM i) i)
  norm_num [Matrix.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im] at hi
  have hdiag : (NeutralResponse.response (I := L (I := I)) i i).re =
      NeutralResponse.baseDiagonal i + 1 := by
    simp [NeutralResponse.response,Matrix.add_apply,Matrix.vecMulVec]
  rw [hdiag] at hi
  have hp := NeutralResponse.baseDiagonal_positive i
  linarith

end
end PrimitiveStanding.JointTests
