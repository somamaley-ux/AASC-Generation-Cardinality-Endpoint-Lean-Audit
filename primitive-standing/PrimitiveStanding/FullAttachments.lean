import PrimitiveStanding.YukawaPacket

/-! Coordinate tensors of the actual charged and Weinberg contractions,
Definition 2.1 and Section 4. Coordinates are extracted by evaluation on
the independent fields' basis vectors. This retains every carrier,
Higgs and multiplicity incidence; it adds no quark/lepton pairing map.
The gauge invariance of the underlying amplitudes is proved in
YukawaPacket and GaugeContractions. -/
namespace PrimitiveStanding.FullAttachments
open Matrix TypedReceiver YukawaPacket
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def basis {A : Type*} [DecidableEq A] (a : A) : A → ℂ := fun b => if b = a then 1 else 0

def up (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ) :
    Matrix (ULift.{u} (Fin 1))
      (CarrierIndex I .quarkLeft × (ULift.{u} (Fin 2) × CarrierIndex I .upRight)) ℂ :=
  fun _ p => YukawaPacket.up Y (basis p.2.1.down)
    (fun i a b => basis p.1 (a,b,i)) (fun j a => basis p.2.2 (a,j))

def down (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ) :
    Matrix (ULift.{u} (Fin 1))
      (CarrierIndex I .quarkLeft × (ULift.{u} (Fin 2) × CarrierIndex I .downRight)) ℂ :=
  fun _ p => YukawaPacket.down Y (basis p.2.1.down)
    (fun i a b => basis p.1 (a,b,i)) (fun j a => basis p.2.2 (a,j))

def charged (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ) :
    Matrix (ULift.{u} (Fin 1))
      (CarrierIndex I .leptonLeft × (ULift.{u} (Fin 2) × CarrierIndex I .chargedRight)) ℂ :=
  fun _ p => YukawaPacket.charged Y (basis p.2.1.down)
    (fun i b => basis p.1 (b,i)) (basis p.2.2)

def weinberg (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) :
    Matrix (ULift.{u} (Fin 1))
      ((ULift.{u} (Fin 2) × CarrierIndex I .leptonLeft) ×
        (ULift.{u} (Fin 2) × CarrierIndex I .leptonLeft)) ℂ :=
  fun _ p => κ p.1.2.2 p.2.2.2 *
    GaugeReceiver.epsilon (basis p.1.1.down) (basis p.1.2.1) *
    GaugeReceiver.epsilon (basis p.2.1.down) (basis p.2.2.1)

theorem up_basis (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (q : CarrierIndex I .quarkLeft) (h : ULift.{u} (Fin 2)) (r : CarrierIndex I .upRight) :
    up Y ⟨0⟩ (q,h,r) = YukawaPacket.up Y (basis h.down)
      (fun i a b => basis q (a,b,i)) (fun j a => basis r (a,j)) := rfl

theorem down_basis (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (q : CarrierIndex I .quarkLeft) (h : ULift.{u} (Fin 2)) (r : CarrierIndex I .downRight) :
    down Y ⟨0⟩ (q,h,r) = YukawaPacket.down Y (basis h.down)
      (fun i a b => basis q (a,b,i)) (fun j a => basis r (a,j)) := rfl

theorem charged_basis (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (l : CarrierIndex I .leptonLeft) (h : ULift.{u} (Fin 2)) (r : CarrierIndex I .chargedRight) :
    charged Y ⟨0⟩ (l,h,r) = YukawaPacket.charged Y (basis h.down)
      (fun i b => basis l (b,i)) (basis r) := rfl

end
end PrimitiveStanding.FullAttachments
