import PrimitiveStanding.ReceiverQuestions

/-! Explicit imported formation/licensing interface, not a new axiom.

SM-1 cited 73-page kernel-final edition, Defs.6.5–6.7, SHA256 06a60c62…;
SM-3 cited 44-page kernel-final edition, Defs.5.1–5.9,6.1, SHA256 ff977804…;
SM-5 cited 35-page kernel-final edition, Sections 5–6,11, SHA256 4cb173a6…;
PCR-5 cited 61-page edition, Section 18, SHA256 c2d89c87….
Exact editions and passages are retained in evidence/ and LEDGER.md.

The imported relation concerns independently formed roles and the fixed
representation/bridge/route signatures. It has no occurrence-cardinality,
rank, phase-value, empirical match, minimality or assignment argument.
Its truth is an explicit upstream premise. This file does not assert an
SM matter-formation theorem or PCR-5 factorization/occupancy theorem. -/
namespace PrimitiveStanding.InheritedLicensing
open TypedReceiver ReceiverInventory TensorWires
universe u

inductive Work where
  | representation (s : Sector)
  | charge (s : Sector)
  | weakChiral (s : Sector)
  | massResponse (s : Sector)
  | flavorRoute
  | boundaryReconstruction
  | higgsBridge
  | lawOnlyWeinberg
  deriving DecidableEq, Fintype

/-- Source/target sorts are actual nominal sorts of the receiving inventory.
The mass-response inputs are the three admitted charged bridge types. -/
def signature : Work → Shape Port × Shape Port
  | .representation s | .charge s | .weakChiral s => (carrier s,carrier s)
  | .massResponse .quarkLeft | .massResponse .upRight => (mult .quarkLeft,mult .upRight)
  | .massResponse .downRight => (mult .quarkLeft,mult .downRight)
  | .massResponse .leptonLeft | .massResponse .chargedRight => (mult .leptonLeft,mult .chargedRight)
  | .flavorRoute => (mult .quarkLeft,mult .quarkLeft)
  | .boundaryReconstruction => (mult .leptonLeft,mult .leptonLeft)
  | .higgsBridge => (higgs,.unit)
  | .lawOnlyWeinberg => (.dual (mult .leptonLeft),mult .leptonLeft)

structure Interface where
  Role : Type u
  licenses : Role → Work → (Shape Port × Shape Port) → Prop

/-- The only imported hypothesis. There is a source role licensing every
required fixed signature. Matrix compatibility is proved separately. -/
def Received (K : Interface) : Prop :=
  ∀ w : Work, ∃ r : K.Role, K.licenses r w (signature w)

theorem received_signature (K : Interface) (h : Received K) (w : Work) :
    ∃ r : K.Role, K.licenses r w (signature w) := h w

end PrimitiveStanding.InheritedLicensing
