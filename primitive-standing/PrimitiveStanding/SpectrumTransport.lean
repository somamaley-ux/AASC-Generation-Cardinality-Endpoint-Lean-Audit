import PrimitiveStanding.MassDetails
import PrimitiveStanding.MatrixTransport

/-! Actual unitary transport of spectral simplicity, used by the numerical
neutral packet. This acts on eigenspaces by the inverse unitary rather
than assuming a simple-spectrum field for the transformed response. -/
namespace PrimitiveStanding.SpectrumTransport
open Matrix MatrixTransport
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

theorem simple_act (U : Matrix.unitaryGroup I ℂ) (A : Matrix I I ℂ)
    (hA : SeparatedSpectrum.SimpleSpectrum A) : SeparatedSpectrum.SimpleSpectrum (act U U A) := by
  intro eigenvalue
  let C := act U U A
  let EC := Module.End.eigenspace (Matrix.toLin' C) eigenvalue
  let EA := Module.End.eigenspace (Matrix.toLin' A) eigenvalue
  let T := Matrix.toLin' (U : Matrix I I ℂ).conjTranspose
  have he : A*(U : Matrix I I ℂ).conjTranspose = (U : Matrix I I ℂ).conjTranspose*C := by
    dsimp [C,act]
    have hu : (U : Matrix I I ℂ).conjTranspose*U = 1 := Unitary.coe_star_mul_self U
    calc
      _ = (((U : Matrix I I ℂ).conjTranspose*U)*A)*(U : Matrix I I ℂ).conjTranspose := by
        rw [hu,one_mul]
      _ = _ := by noncomm_ring
  have into (x : EC) : T x.val ∈ EA := by
    have hx : C *ᵥ x.val = eigenvalue • x.val := Module.End.mem_eigenspace_iff.mp x.property
    apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ ((U : Matrix I I ℂ).conjTranspose *ᵥ x.val) =
      eigenvalue • ((U : Matrix I I ℂ).conjTranspose *ᵥ x.val)
    rw [Matrix.mulVec_mulVec,he,←Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul]
  let f : EC →ₗ[ℂ] EA := (T.comp EC.subtype).codRestrict EA into
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Matrix.mulVec_injective_of_isUnit (Unitary.toUnits (star U)).isUnit
    exact congrArg Subtype.val hxy
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (hA eigenvalue)

end
end PrimitiveStanding.SpectrumTransport
