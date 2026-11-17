import PrimitiveStanding.NumericalReceipt
import PrimitiveStanding.PhysicalOccupation

/-! Exact Prop.4.4 physical occupation, on the nominal quark carrier of
the displayed numerical A. The generic uniform receiver's different
diagonal parameters are not substituted. Intrinsic exhaustion and full
response algebra are proved on these actual matrices. -/
namespace PrimitiveStanding.NumericalOccupation
open Matrix TypedReceiver JointArchitecture ClosedOccupation
noncomputable section

abbrev Q := Copy .quarkLeft (Fin 3)
def diagonal (i : Q) : ℂ := (NumericalCharged.a (displayEquiv .quarkLeft (Fin 3) i) : ℂ)
def Inventory := IntrinsicProjectors.Inventory diagonal

def inventoryEquiv : Fin 3 ≃ Inventory :=
  (displayEquiv .quarkLeft (Fin 3)).symm.trans
    (IntrinsicProjectors.inventoryEquiv diagonal
      (Complex.ofReal_injective.comp (NumericalCharged.a_injective.comp
        (displayEquiv .quarkLeft (Fin 3)).injective)))

theorem inventory_card : Nat.card Inventory = 3 := by
  simpa using (Nat.card_congr inventoryEquiv).symm

theorem actual_response : Matrix.diagonal diagonal =
    displayedMap .quarkLeft .quarkLeft PacketAlgebra.A := by
  rw [NumericalCharged.A_eq]
  ext i j
  cases i with | position i =>
    cases j with | position j =>
      simp [diagonal,displayedMap,displayEquiv,Matrix.diagonal]

theorem full_algebra : Algebra.adjoin ℂ
    ({PacketAlgebra.A,PacketAlgebra.B} : Set (Matrix (Fin 3) (Fin 3) ℂ)) = ⊤ := by
  rw [NumericalCharged.A_eq]
  apply MatrixGeneration.full_algebra _ (Complex.ofReal_injective.comp NumericalCharged.a_injective)
  intro i j hij
  rw [←NumericalCharged.B_eq,UniformResponse.response_offdiagonal _ _ hij]
  exact norm_ne_zero_iff.mp (by rw [UniformResponse.norm_phaseExp]; norm_num)

def roleEquiv (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K) :
    Role K licenses (SourceCorrespondence.additional (NumericalReceipt.otherModels K)) ≃ Inventory :=
  let c := NumericalReceipt.positive K licenses
  (Equiv.ofBijective c.assignment.occupant
    ⟨c.assignment.injective,ClosedOccupation.complete_surjective K licenses
      (SourceCorrespondence.additional (NumericalReceipt.otherModels K)) c.live c.assignment c.complete⟩).trans inventoryEquiv

theorem actual_intrinsic (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K)
    (r : Role K licenses (SourceCorrespondence.additional (NumericalReceipt.otherModels K))) :
    ((roleEquiv K licenses r).val).IsHermitian ∧
    (roleEquiv K licenses r).val*(roleEquiv K licenses r).val = (roleEquiv K licenses r).val ∧
    (roleEquiv K licenses r).val.rank = 1 ∧
    Commute (roleEquiv K licenses r).val (displayedMap .quarkLeft .quarkLeft PacketAlgebra.A) := by
  rw [←actual_response]
  exact (roleEquiv K licenses r).property

theorem exhausted (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K)
    (P : Inventory) : ∃ r, roleEquiv K licenses r = P := (roleEquiv K licenses).surjective P

theorem orthogonal (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K)
    (r s : Role K licenses (SourceCorrespondence.additional (NumericalReceipt.otherModels K))) (hrs : r ≠ s) :
    (roleEquiv K licenses r).val*(roleEquiv K licenses s).val = 0 := by
  classical
  have h := PhysicalOccupation.orthogonal (I := Fin 3) K licenses
    (SourceCorrespondence.additional (NumericalReceipt.otherModels K))
    (NumericalReceipt.positive K licenses).assignment r s
  rw [if_neg hrs] at h
  exact h

theorem resolution (K : InheritedLicensing.Interface) (licenses : InheritedLicensing.Received K) :
    letI : Fintype (Role K licenses (SourceCorrespondence.additional (NumericalReceipt.otherModels K))) :=
      Fintype.ofEquiv (Fin 3) (roleCoordinate K licenses (SourceCorrespondence.additional (NumericalReceipt.otherModels K)))
    ∑ r, (roleEquiv K licenses r).val = 1 := by
  exact PhysicalOccupation.resolution K licenses
    (SourceCorrespondence.additional (NumericalReceipt.otherModels K)) NumericalCharged.live
    (NumericalReceipt.positive K licenses).assignment (NumericalReceipt.positive K licenses).complete

end
end PrimitiveStanding.NumericalOccupation
