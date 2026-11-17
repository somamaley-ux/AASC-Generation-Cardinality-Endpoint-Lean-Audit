import Mathlib.Tactic

/-! PDF p.25, Theorem 6.8. The exact source and its Companion contract
were consulted before this construction. Actual finite proof trees and
macro-expansion derivations replace a supplied 'conservative' field. -/
namespace PrimitiveStanding.GroundedAuthority
universe u
variable {F : Type u}

structure Rule (F : Type u) where
  premises : Finset F
  conclusion : F

inductive Derives (L : Set (Rule F)) (S : Set F) : F → Prop where
  | ground {b} : b ∈ S → Derives L S b
  | rule (r : Rule F) : r ∈ L →
      (∀ a ∈ r.premises, Derives L S a) → Derives L S r.conclusion

theorem substitute_ground_derivations {L : Set (Rule F)} {A S : Set F}
    (grounds : ∀ a ∈ A, Derives L S a) {b : F} (h : Derives L A b) : Derives L S b := by
  induction h with
  | ground hb => exact grounds _ hb
  | rule r hr _ ih => exact .rule r hr ih

theorem monotone_rules {L K : Set (Rule F)} (hLK : L ⊆ K) {S : Set F} {b : F}
    (h : Derives L S b) : Derives K S b := by
  induction h with
  | ground hb => exact .ground hb
  | rule r hr _ ih => exact .rule r (hLK hr) ih

/-- Every macro carries an actual finite original derivation from its premises.
No new original ground or independent qualification axiom is introduced. -/
theorem conservative_macros (L₀ M : Set (Rule F))
    (expansion : ∀ r ∈ M, Derives L₀ (r.premises : Set F) r.conclusion)
    (S : Set F) (b : F) : Derives (L₀ ∪ M) S b ↔ Derives L₀ S b := by
  constructor
  · intro h
    induction h with
    | ground hb => exact .ground hb
    | rule r hr _ ih =>
      rcases hr with h₀ | hM
      · exact .rule r h₀ ih
      · exact substitute_ground_derivations ih (expansion r hM)
  · exact monotone_rules Set.subset_union_left

theorem conservative_closure (L₀ M : Set (Rule F))
    (expansion : ∀ r ∈ M, Derives L₀ (r.premises : Set F) r.conclusion)
    (S : Set F) : {b | Derives (L₀ ∪ M) S b} = {b | Derives L₀ S b} := by
  ext b
  exact conservative_macros L₀ M expansion S b

/-- Added grounds are harmless only when their original statements already
have original derivations. This is the source's explicit condition. -/
theorem derived_grounds (L₀ : Set (Rule F)) (S A : Set F)
    (grounded : ∀ a ∈ A, Derives L₀ S a) {b : F}
    (h : Derives L₀ (S ∪ A) b) : Derives L₀ S b := by
  apply substitute_ground_derivations (b := b) (A := S ∪ A) _ h
  intro a ha
  rcases ha with hs | hA
  · exact .ground hs
  · exact grounded a hA

end PrimitiveStanding.GroundedAuthority
