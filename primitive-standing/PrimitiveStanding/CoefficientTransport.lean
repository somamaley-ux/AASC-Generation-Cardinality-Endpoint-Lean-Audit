import PrimitiveStanding.RealRank
import PrimitiveStanding.UniformResponse

/-! Prop.4.3: explicit coefficient transport between the additive period-one
phase convention and U(1), on the ACTUAL cochain/gradient quotient for any
occurrence type. No finite/count/rank premise. Exact §4 and Companion
final-loop-audit-contract.json consulted before this construction. -/
namespace PrimitiveStanding.CoefficientTransport
noncomputable section
universe u v w
variable {I : Type u} {B : Type v} {C : Type w} [AddCommGroup B] [AddCommGroup C]

def cochain (f : B →+ C) : Cochain I B →+ Cochain I C where
  toFun c := ⟨fun i j => f (c.val i j),⟨by
    intro i; change f (c.val i i) = 0; rw [diagonal,map_zero],by
    intro i j; change f (c.val i j) = -f (c.val j i); rw [skew c i j,map_neg]⟩⟩
  map_zero' := by apply Subtype.ext; funext i j; exact map_zero f
  map_add' c d := by apply Subtype.ext; funext i j; exact map_add f _ _

theorem cochain_gradient (f : B →+ C) (φ : I → B) :
    cochain f (gradient φ) = gradient (fun i => f (φ i)) := by
  apply Subtype.ext; funext i j
  exact map_sub f _ _

def quotient (f : B →+ C) : PhaseQuotient I B →+ PhaseQuotient I C :=
  QuotientAddGroup.lift _ (phaseClass.comp (cochain f)) (by
    rintro c ⟨φ,rfl⟩
    change phaseClass (cochain f (gradient φ)) = 0
    rw [cochain_gradient]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩)

theorem reader_quotient (f : B →+ C) (q : PhaseQuotient I B) (a b c : I) :
    triangleReader a b c (quotient f q) = f (triangleReader a b c q) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (gradient (I := I) (B := B)).range q
  change f (x.val a b) + f (x.val b c) + f (x.val c a) =
    f (x.val a b + x.val b c + x.val c a)
  rw [map_add,map_add]

def quotientEquiv (e : B ≃+ C) : PhaseQuotient I B ≃+ PhaseQuotient I C where
  __ := quotient e.toAddMonoidHom
  invFun := quotient e.symm.toAddMonoidHom
  left_inv q := by
    apply triangleReader_injective
    funext a b c
    change triangleReader a b c (quotient e.symm.toAddMonoidHom
      (quotient e.toAddMonoidHom q)) = _
    rw [reader_quotient,reader_quotient]
    exact e.symm_apply_apply _
  right_inv q := by
    apply triangleReader_injective
    funext a b c
    change triangleReader a b c (quotient e.toAddMonoidHom
      (quotient e.symm.toAddMonoidHom q)) = _
    rw [reader_quotient,reader_quotient]
    exact e.apply_symm_apply _

theorem live_iff (e : B ≃+ C) (q : PhaseQuotient I B) :
    Live (quotientEquiv e q) ↔ Live q := by
  change (quotientEquiv e q + quotientEquiv e q ≠ 0) ↔ q+q ≠ 0
  rw [←map_add,←(map_zero (quotientEquiv e))]
  exact (quotientEquiv e).injective.ne_iff

def circleCoefficient : Phase ≃+ Additive Circle :=
  (AddEquiv.additiveMultiplicative (G := Phase)).symm.trans
    (MulEquiv.toAdditive RealRank.phaseCircle)

def circleQuotient (I : Type u) : PhaseQuotient I Phase ≃+ PhaseQuotient I (Additive Circle) :=
  quotientEquiv circleCoefficient

theorem physical_reader (q : PhaseQuotient I Phase) (a b c : I) :
    ((Additive.toMul (triangleReader a b c (circleQuotient I q)) : Circle) : ℂ) =
      UniformResponse.phaseExp (triangleReader a b c q) := by
  change ((Additive.toMul (triangleReader a b c (quotient circleCoefficient.toAddMonoidHom q)) : Circle) : ℂ) = _
  rw [reader_quotient]
  rfl
end
end PrimitiveStanding.CoefficientTransport
