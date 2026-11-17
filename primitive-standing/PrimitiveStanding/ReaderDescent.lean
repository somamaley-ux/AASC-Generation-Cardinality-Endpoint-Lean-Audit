import Mathlib.Tactic

/-! PDF pp.24–25, Proposition 6.7. Actual nonempty receipt fibres are used.
The outcome type may contain admission and failure status. Instantiating this
with a physical original reader requires its declared meaning and domains. -/
namespace PrimitiveStanding.ReaderDescent
universe u v w
variable {E : Type u} {P : Type v} {Y : Type w}

def Admitted (Z : E → P → Prop) := {e : E // ∃ p, Z e p}

def Conserves (Z : E → P → Prop) (k : P → Y) (h : Admitted Z → Y) : Prop :=
  ∀ e : Admitted Z, ∀ p, Z e.val p → h e = k p

def FibreConstant (Z : E → P → Prop) (k : P → Y) : Prop :=
  ∀ e p p', Z e p → Z e p' → k p = k p'

theorem descent_iff_fibre_constant (Z : E → P → Prop) (k : P → Y) :
    (∃ h : Admitted Z → Y, Conserves Z k h) ↔ FibreConstant Z k := by
  classical
  constructor
  · rintro ⟨h,hc⟩ e p p' hp hp'
    let a : Admitted Z := ⟨e,p,hp⟩
    exact (hc a p hp).symm.trans (hc a p' hp')
  · intro hf
    refine ⟨fun e => k (Classical.choose e.property),?_⟩
    intro e p hp
    exact hf e.val _ p (Classical.choose_spec e.property) hp

theorem unique_descent (Z : E → P → Prop) (k : P → Y)
    (h h' : Admitted Z → Y) (hc : Conserves Z k h) (hc' : Conserves Z k h') : h = h' := by
  funext e
  obtain ⟨p,hp⟩ := e.property
  exact (hc e p hp).trans (hc' e p hp).symm

theorem exists_unique_descent (Z : E → P → Prop) (k : P → Y)
    (hf : FibreConstant Z k) : ∃! h : Admitted Z → Y, Conserves Z k h := by
  obtain ⟨h,hc⟩ := (descent_iff_fibre_constant Z k).mpr hf
  exact ⟨h,hc,fun h' hc' => unique_descent Z k h' h hc' hc⟩

end PrimitiveStanding.ReaderDescent
