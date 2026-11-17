import PrimitiveStanding.P0Reception

/-! Source §7 lines 6–11 and §6 “Capacity through physical fixation”.
These are manuscript-contained exports, not applications to FCGS/CSP.
Companion final-receiving-audit-contract.json and exact TeX consulted. -/
namespace PrimitiveStanding.ReceivingScope
noncomputable section
universe u v

/-- The complementary two-step term in the original receiving discussion.
Only idempotence is needed for the algebraic identity; orthogonal P and
self-adjoint H in the source satisfy this stronger theorem's premise. -/
theorem complementary_response {R : Type*} [Ring R] (P H : R) (hP : P*P = P) :
    P*H^2*P - (P*H*P)^2 = P*H*(1-P)*H*P := by
  have he : (P*H*P)^2 = P*H*P*H*P := by
    rw [pow_two]
    calc
      _ = P*H*(P*P)*H*P := by simp only [mul_assoc]
      _ = _ := by rw [hP]
  rw [he,pow_two,mul_sub,sub_mul,sub_mul,mul_one]
  simp only [mul_assoc]

/-- One actual admitted family and its two alternative points. The
current point is not required to be live or to be a primitive witness. -/
theorem capacity_and_current (K : InheritedLicensing.Interface.{v})
    (licenses : InheritedLicensing.Received K) {I : Type u}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (witness current : PhaseQuotient I Phase) (live : Live witness) :
    (∀ q : PhaseQuotient I Phase,
      Nonempty (PhysicalReceipt.Receipt K (completeComparison I) q)) ∧
    Live witness ∧
    Nonempty (PhysicalReceipt.Receipt K (completeComparison I) witness) ∧
    Nonempty (PhysicalReceipt.Receipt K (completeComparison I) current) := by
  have family := fun q => PhysicalReceipt.uniform K licenses (completeComparison I)
    (completeComparison_complete I) q
  exact ⟨family,live,family witness,family current⟩

/-- An explicit CP-conserving current point in the same finite receiving
family as the live capacity witness. No dynamics between them is asserted. -/
theorem zero_current_received (K : InheritedLicensing.Interface.{v})
    (licenses : InheritedLicensing.Received K) {I : Type u}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (witness : PhaseQuotient I Phase) (live : Live witness) :
    Nonempty (PhysicalReceipt.Receipt K (completeComparison I) witness) ∧
    Nonempty (PhysicalReceipt.Receipt K (completeComparison I) 0) ∧
    ¬Live (0 : PhaseQuotient I Phase) := by
  have h := capacity_and_current K licenses witness 0 live
  exact ⟨h.2.2.1,h.2.2.2,by simp [Live]⟩
end
end PrimitiveStanding.ReceivingScope
