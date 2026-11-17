import PrimitiveStanding.ClosedOccupation

/-! Section 4's intrinsic spectral candidates and Theorem 5.4's physical
occupation. Occurrence labels are transported into the actual rank-one
projection inventory on the nominal quark copy. Completeness exhausts
every intrinsic projection; orthogonality and identity resolution are
proved for the occupied projections. -/
namespace PrimitiveStanding.PhysicalOccupation
open Matrix TypedReceiver JointArchitecture ClosedOccupation
noncomputable section
universe u v
variable {I : Type u} [Fintype I] [DecidableEq I]

def quarkDiagonal (i : Copy .quarkLeft I) : ℂ :=
  (SharedMatrixPacket.upDiagonal (displayEquiv .quarkLeft I i) : ℂ)

def Inventory := IntrinsicProjectors.Inventory (quarkDiagonal (I := I))

def inventoryEquiv : I ≃ Inventory (I := I) :=
  (displayEquiv .quarkLeft I).symm.trans
    (IntrinsicProjectors.inventoryEquiv quarkDiagonal
      (Complex.ofReal_injective.comp (SharedMatrixPacket.upDiagonal_injective.comp
        (displayEquiv .quarkLeft I).injective)))

theorem actual_charged_response : Matrix.diagonal (quarkDiagonal (I := I)) =
    displayedMap .quarkLeft .quarkLeft (SharedMatrixPacket.A (I := I)) := by
  ext i j
  cases i with | position i =>
    cases j with | position j =>
      simp [quarkDiagonal,displayedMap,displayEquiv,SharedMatrixPacket.A,Matrix.diagonal]

def leptonDiagonal (i : Copy .leptonLeft I) : ℂ :=
  (SharedMatrixPacket.chargedDiagonal (displayEquiv .leptonLeft I i) : ℂ)

theorem actual_lepton_response : Matrix.diagonal (leptonDiagonal (I := I)) =
    displayedMap .leptonLeft .leptonLeft (SharedMatrixPacket.C (I := I)) := by
  ext i j
  cases i with | position i =>
    cases j with | position j =>
      simp [leptonDiagonal,displayedMap,displayEquiv,SharedMatrixPacket.C,Matrix.diagonal]

theorem boundary_is_spectral (i : Copy .leptonLeft I) :
    (UniformResponse.occurrence i).IsHermitian ∧
    UniformResponse.occurrence i * UniformResponse.occurrence i = UniformResponse.occurrence i ∧
    (UniformResponse.occurrence i).rank = 1 ∧
    Commute (UniformResponse.occurrence i)
      (displayedMap .leptonLeft .leptonLeft (SharedMatrixPacket.C (I := I))) := by
  rw [←actual_lepton_response]
  exact (IntrinsicProjectors.inventoryEquiv leptonDiagonal
    (Complex.ofReal_injective.comp (SharedMatrixPacket.chargedDiagonal_injective.comp
      (displayEquiv .leptonLeft I).injective)) i).property

omit [Fintype I] [DecidableEq I] in
theorem no_pairing_generator : ¬Nonempty (ReceiverInventory.Generator I
    (ReceiverInventory.mult .quarkLeft) (ReceiverInventory.mult .leptonLeft)) := by
  rintro ⟨g⟩
  cases g

variable (K : InheritedLicensing.Interface.{v}) (licenses : InheritedLicensing.Received K)
variable (extra : Additional.{u}) {q : PhaseQuotient I Phase}

local instance roleDecidable : DecidableEq (Role K licenses extra) := Classical.decEq _

def positioned (a : Assignment K licenses extra q) (r : Role K licenses extra) :
    Matrix (Copy .quarkLeft I) (Copy .quarkLeft I) ℂ :=
  UniformResponse.occurrence (.position (a.occupant r))

theorem positioned_intrinsic (a : Assignment K licenses extra q) (r : Role K licenses extra) :
    (positioned K licenses extra a r).IsHermitian ∧
    positioned K licenses extra a r * positioned K licenses extra a r = positioned K licenses extra a r ∧
    (positioned K licenses extra a r).rank = 1 ∧
    Commute (positioned K licenses extra a r) (displayedMap .quarkLeft .quarkLeft SharedMatrixPacket.A) := by
  rw [←actual_charged_response]
  exact (inventoryEquiv (I := I) (a.occupant r)).property

theorem orthogonal (a : Assignment K licenses extra q) (r s : Role K licenses extra) :
    positioned K licenses extra a r * positioned K licenses extra a s =
      if r = s then positioned K licenses extra a r else 0 := by
  classical
  unfold positioned
  rw [IntrinsicProjectors.occurrence_product]
  have h : (Copy.position (s := Sector.quarkLeft) (a.occupant r) : Copy .quarkLeft I) =
      Copy.position (a.occupant s) ↔ r = s := by
    constructor
    · intro he
      apply a.injective
      exact congrArg (displayEquiv .quarkLeft I) he
    · rintro rfl; rfl
  simp only [h]

def completeBijection (hq : Live q) (a : Assignment K licenses extra q)
    (hc : Complete K licenses extra a) : Role K licenses extra ≃ Inventory (I := I) :=
  (Equiv.ofBijective a.occupant
    ⟨a.injective,complete_surjective K licenses extra hq a hc⟩).trans inventoryEquiv

theorem full_intrinsic_union (hq : Live q) (P : Inventory (I := I)) :
    ∃ (a : Assignment K licenses extra q) (r : Role K licenses extra),
      inventoryEquiv (a.occupant r) = P := by
  obtain ⟨a,r,hr⟩ := full_live_union K licenses extra q hq (inventoryEquiv.symm P)
  exact ⟨a,r,by rw [hr,Equiv.apply_symm_apply]⟩

theorem resolution (hq : Live q) (a : Assignment K licenses extra q)
    (hc : Complete K licenses extra a) :
    letI : Fintype (Role K licenses extra) := Fintype.ofEquiv (Fin 3) (roleCoordinate K licenses extra)
    ∑ r, positioned K licenses extra a r = 1 := by
  letI : Fintype (Role K licenses extra) := Fintype.ofEquiv (Fin 3) (roleCoordinate K licenses extra)
  let e := (Equiv.ofBijective a.occupant
    ⟨a.injective,complete_surjective K licenses extra hq a hc⟩).trans (displayEquiv .quarkLeft I).symm
  change ∑ r, positioned K licenses extra a r = 1
  calc
    _ = ∑ i : Copy .quarkLeft I, UniformResponse.occurrence i :=
      Equiv.sum_comp e UniformResponse.occurrence
    _ = 1 := IntrinsicProjectors.occurrence_resolution

end
end PrimitiveStanding.PhysicalOccupation
