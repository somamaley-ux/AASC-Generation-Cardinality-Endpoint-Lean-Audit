import PrimitiveStanding.GeneralTemplate
import PrimitiveStanding.ManuscriptCertificate

/-! Explicit P0 instantiation of the general manuscript chain, Thms.3.5,
3.8,5.1 and Cor.5.2. Exact Companion contracts p0-reception/p0-minimum
and read-only AASC RoleOccupancyGeneration consulted. Every minimal-live
physical receipt is CONSTRUCTED. Neither generic Reception nor count
three is imported as a P0 premise. All candidate carrier types are open. -/
namespace PrimitiveStanding.P0Reception
noncomputable section
universe u v w

def target (K : InheritedLicensing.Interface.{v}) (M : SourceCorrespondence.OtherModels.{u,w}) :
    GeneralJoint.Target.{u} Phase := fun _ q => SourceCorrespondence.WitnessAdequate K M q

def uniform (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w}) : GeneralTemplate.Uniform (target K M) := by
  classical
  refine ⟨fun _ h => h.1,?_⟩
  intro I q hm
  obtain ⟨e⟩ := minimal_live_three q hm
  letI : Fintype I := Fintype.ofEquiv (Fin 3) e
  letI : Nonempty I := ⟨e 0⟩
  exact ⟨hm.1,⟨.displayed (JointArchitecture.construct K licenses q)⟩⟩

def reception (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w}) : GeneralJoint.Reception (target K M) :=
  GeneralTemplate.reception (target K M) ⟨quarterTurn,quarterTurn_reversal_sensitive⟩ (uniform K licenses M)

theorem minimal_bridge (K : InheritedLicensing.Interface.{v})
    (M : SourceCorrespondence.OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) :
    GeneralJoint.Minimal (target K M) q ↔ SourceCorrespondence.Minimal K M q := Iff.rfl

theorem uniform_adequacy (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w}) {I : Type u} (q : PhaseQuotient I Phase) :
    SourceCorrespondence.Minimal K M q ↔ Live q ∧ ThreePositions I :=
  (minimal_bridge K M q).symm.trans
    (GeneralTemplate.minimal_iff (target K M) ⟨quarterTurn,quarterTurn_reversal_sensitive⟩ (uniform K licenses M) q)

/-- Actual attained least occurrence cost for all original witness records,
including arbitrary additional models and infinite candidate carriers. -/
theorem least_cost (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w}) :
    (∃ (I : Type u) (q : PhaseQuotient I Phase),
      SourceCorrespondence.WitnessAdequate K M q ∧ Cardinal.mk I = 3) ∧
    ∀ (I : Type u) (q : PhaseQuotient I Phase),
      SourceCorrespondence.WitnessAdequate K M q → (3 : Cardinal.{u}) ≤ Cardinal.mk I :=
  GeneralJoint.least_cardinality (target K M) (reception K licenses M)

theorem no_surplus (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w})
    (T : JointArchitecture.Completion K (SourceCorrespondence.additional M))
    {n : ℕ} (c : ManuscriptCertificate.Closed K M T n) :
    GeneralJoint.Minimal (target K M) c.phase := by
  obtain ⟨e⟩ := JointArchitecture.completion_three K licenses (SourceCorrespondence.additional M) T
  have ht : ThreePositions c.Carrier := ⟨e.trans (Equiv.ofBijective c.preassignment.occupant
    ⟨c.preassignment.distinct,ManuscriptCertificate.complete_surjective K licenses M T
      c.holonomy c.preassignment c.coverage⟩)⟩
  exact (GeneralTemplate.minimal_iff (target K M) ⟨quarterTurn,quarterTurn_reversal_sensitive⟩
    (uniform K licenses M) c.phase).mpr ⟨c.holonomy,ht⟩

/-- The manuscript's general original-certificate route, now instantiated:
reception, no surplus and the positive original certificate are proved. -/
theorem closed_original_route (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
    (M : SourceCorrespondence.OtherModels.{u,w})
    (T : JointArchitecture.Completion K (SourceCorrespondence.additional M)) (n : ℕ) :
    Nonempty (ManuscriptCertificate.Closed K M T n) ↔ n = 3 := by
  apply GeneralJoint.original_closed_iff (target K M) (reception K licenses M)
    (fun n => Nonempty (ManuscriptCertificate.Closed K M T n))
  · intro k hc
    obtain ⟨c⟩ := hc
    exact ⟨c.Carrier,c.phase,c.cardinal,no_surplus K licenses M T c⟩
  · exact ⟨ManuscriptCertificate.receive K licenses M T (SourceCorrespondence.positive K licenses M)⟩

end
end PrimitiveStanding.P0Reception
