import PrimitiveStanding.ClosedOccupation
import PrimitiveStanding.TriangleCoordinate
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! Corollary 5.5. Real scalar structure on the actual cochain/gradient
quotient and its linear dimension, after the joint template is derived.
The additive integral and phase-group quotients are exported on that same
derived role architecture. Rank one is not a premise of occupation. -/
namespace PrimitiveStanding.RealRank
noncomputable section
universe u v w

def cochainSubmodule (I : Type u) : Submodule ℝ (I → I → ℝ) where
  carrier := (cochains I ℝ : Set (I → I → ℝ))
  zero_mem' := (cochains I ℝ).zero_mem
  add_mem' := (cochains I ℝ).add_mem
  smul_mem' a c hc := by
    constructor
    · intro i; simp [hc.1 i]
    · intro i j; simp only [Pi.smul_apply,smul_eq_mul,hc.2 i j,mul_neg]

instance cochainModule (I : Type u) : Module ℝ (Cochain I ℝ) :=
  inferInstanceAs (Module ℝ (cochainSubmodule I))

def gradientLinear (I : Type u) : (I → ℝ) →ₗ[ℝ] Cochain I ℝ where
  toFun := gradient
  map_add' := gradient.map_add
  map_smul' a θ := by
    apply Subtype.ext
    funext i j
    change a*θ j-a*θ i = a*(θ j-θ i)
    ring

abbrev Space (I : Type u) := (Cochain I ℝ) ⧸ (gradientLinear I).range

instance quotientModule (I : Type u) : Module ℝ (PhaseQuotient I ℝ) :=
  inferInstanceAs (Module ℝ (Space I))

def quotientCongr {I : Type u} {J : Type w} (B : Type v) [AddCommGroup B] (e : I ≃ J) :
    PhaseQuotient I B ≃+ PhaseQuotient J B where
  toFun := restrict e.symm
  invFun := restrict e
  left_inv q := by
    apply triangleReader_injective
    funext a b c
    simp only [reader_restrict,Equiv.symm_apply_apply]
  right_inv q := by
    apply triangleReader_injective
    funext a b c
    simp only [reader_restrict,Equiv.apply_symm_apply]
  map_add' := (restrict e.symm).map_add

def quotientLinearCongr {I : Type u} {J : Type w} (e : I ≃ J) :
    PhaseQuotient I ℝ ≃ₗ[ℝ] PhaseQuotient J ℝ where
  __ := quotientCongr ℝ e
  map_smul' a q := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := ℝ)).range q
    rfl

def triangleLinear : PhaseQuotient (Fin 3) ℝ ≃ₗ[ℝ] ℝ where
  __ := triangleCoordinate ℝ
  map_smul' a q := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := Fin 3) (B := ℝ)).range q
    change a*c.val 0 1+a*c.val 1 2+a*c.val 2 0 = a*(c.val 0 1+c.val 1 2+c.val 2 0)
    ring

theorem triangle_finrank : Module.finrank ℝ (PhaseQuotient (Fin 3) ℝ) = 1 := by
  rw [triangleLinear.finrank_eq]
  exact Module.finrank_self ℝ

def phaseCircleHom : Multiplicative Phase →* Circle where
  toFun x := AddCircle.toCircle (Multiplicative.toAdd x)
  map_one' := AddCircle.toCircle_zero
  map_mul' x y := AddCircle.toCircle_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

def phaseCircle : Multiplicative Phase ≃* Circle :=
  MulEquiv.ofBijective phaseCircleHom ⟨by
    intro x y h
    exact (AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)) h,by
    intro z
    let e := AddCircle.homeomorphCircle (T := (1:ℝ)) (by norm_num : (1:ℝ) ≠ 0)
    refine ⟨Multiplicative.ofAdd (e.symm z),?_⟩
    change AddCircle.toCircle (e.symm z) = z
    rw [←AddCircle.homeomorphCircle_apply (by norm_num : (1:ℝ) ≠ 0)]
    exact e.apply_symm_apply z⟩

variable (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
variable (extra : JointArchitecture.Additional.{u})

def roleQuotient (B : Type*) [AddCommGroup B] :
    PhaseQuotient (JointArchitecture.Role K licenses extra) B ≃+ B :=
  (quotientCongr B (JointArchitecture.roleCoordinate K licenses extra).symm).trans (triangleCoordinate B)

def roleReal : PhaseQuotient (JointArchitecture.Role K licenses extra) ℝ ≃ₗ[ℝ] ℝ :=
  (quotientLinearCongr (JointArchitecture.roleCoordinate K licenses extra).symm).trans triangleLinear

def roleCircle : Multiplicative (PhaseQuotient (JointArchitecture.Role K licenses extra) Phase) ≃* Circle :=
  (AddEquiv.toMultiplicative (roleQuotient K licenses extra Phase)).trans phaseCircle

theorem role_finrank : Module.finrank ℝ
    (PhaseQuotient (JointArchitecture.Role K licenses extra) ℝ) = 1 := by
  rw [(roleReal K licenses extra).finrank_eq]
  exact Module.finrank_self ℝ

end
end PrimitiveStanding.RealRank
