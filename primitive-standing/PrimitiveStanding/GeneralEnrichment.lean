import PrimitiveStanding.ReaderDescent

/-! Prop.3.11, DOI 22877229 p.12, SHA dec4b1c… . Exact source/Companion
general-enrichment-source-contract.json and read-only StandingAdmissibleTransport
consulted. The ORIGINAL reader is on E; the primitive reader is constructed,
not independently prescribed. A proposed surjection is an explicit premise,
not a selected triangle or an inferred compression of a physical packet. -/
namespace PrimitiveStanding.GeneralEnrichment
noncomputable section
universe u v w x
variable {E : Type u} {P : Type v} {Y : Type w}

def FibreConstant (interpretation : E → P) (original : E → Y) : Prop :=
  ∀ e e', interpretation e = interpretation e' → original e = original e'

theorem factorization_iff (interpretation : E → P) (surjective : Function.Surjective interpretation)
    (original : E → Y) :
    (∃ primitive : P → Y, original = primitive ∘ interpretation) ↔
      FibreConstant interpretation original := by
  constructor
  · rintro ⟨primitive,rfl⟩ e e' he
    exact congrArg primitive he
  · intro hf
    let primitive : P → Y := fun p => original (Classical.choose (surjective p))
    refine ⟨primitive,funext (fun e => ?_)⟩
    exact hf e _ (Classical.choose_spec (surjective (interpretation e))).symm

theorem unique_factorization (interpretation : E → P) (surjective : Function.Surjective interpretation)
    (original : E → Y) (hf : FibreConstant interpretation original) :
    ∃! primitive : P → Y, original = primitive ∘ interpretation := by
  obtain ⟨k,hk⟩ := (factorization_iff interpretation surjective original).mpr hf
  refine ⟨k,hk,?_⟩
  intro k' hk'
  funext p
  obtain ⟨e,rfl⟩ := surjective p
  exact (congrFun hk' e).symm.trans (congrFun hk e)

theorem family_iff {Q : Type x} (Y : Q → Type w)
    (interpretation : E → P) (surjective : Function.Surjective interpretation)
    (original : ∀ q, E → Y q) :
    (∃ primitive : ∀ q, P → Y q, ∀ q, original q = primitive q ∘ interpretation) ↔
      ∀ q, FibreConstant interpretation (original q) := by
  constructor
  · rintro ⟨k,hk⟩ q
    exact (factorization_iff interpretation surjective (original q)).mp ⟨k q,hk q⟩
  · intro h
    choose k hk using fun q => (factorization_iff interpretation surjective (original q)).mpr (h q)
    exact ⟨k,hk⟩

theorem lost_original_distinction (interpretation : E → P) (original : E → Y)
    (h : ¬FibreConstant interpretation original) :
    ∃ e e', interpretation e = interpretation e' ∧ original e ≠ original e' := by
  classical
  unfold FibreConstant at h
  push_neg at h
  exact h

def receivedCount (interpretation : E → P) (primitiveCount : P → ℕ) : E → ℕ :=
  primitiveCount ∘ interpretation

theorem count_of_interpreted_object (interpretation : E → P) (primitiveCount : P → ℕ) (e : E) :
    receivedCount interpretation primitiveCount e = primitiveCount (interpretation e) := rfl

end
end PrimitiveStanding.GeneralEnrichment
