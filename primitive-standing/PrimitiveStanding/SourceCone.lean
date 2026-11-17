import Mathlib.Logic.Function.Basic

/-! Physical-source overlap diagrams, in the sense used by PCR-5 Def.11.1,
Thm.11.2 and Section 18. The separately retained PCR-4 Def.7.2 clarifies
the same projection/restriction meaning. A point in the source is required:
an empty apex cannot certify coexistence. No metadata participates. -/
namespace PrimitiveStanding.SourceCone
universe u v w x

structure Diagram (View : Type u) where
  Object : View → Type v
  Arrow : View → View → Type w
  map : ∀ {a b}, Arrow a b → Object a → Object b

namespace Diagram
variable {View : Type u} (D : Diagram.{u,v,w} View)

inductive Path : View → View → Type (max u w) where
  | identity (a) : Path a a
  | step {a b c} (e : D.Arrow a b) (p : Path b c) : Path a c

def pathMap : ∀ {a b}, D.Path a b → D.Object a → D.Object b
  | _,_,.identity _ => id
  | _,_,.step e p => pathMap p ∘ D.map e

structure Cone (Source : Type x) where
  projection : ∀ a, Source → D.Object a
  commute : ∀ {a b} (e : D.Arrow a b) (s : Source),
    D.map e (projection a s) = projection b s

/-- Restricting or reparameterizing one actual source transports every
coordinate through the same map. -/
def Cone.pullback {Source : Type x} {T : Type*} (c : D.Cone Source) (f : T → Source) :
    D.Cone T where
  projection a t := c.projection a (f t)
  commute e t := c.commute e (f t)

theorem Cone.pullback_comp {Source : Type x} {T V : Type*} (c : D.Cone Source)
    (f : T → Source) (g : V → T) :
    Cone.pullback D (Cone.pullback D c f) g = Cone.pullback D c (f ∘ g) := rfl

theorem Cone.path_commute {Source : Type x} (c : D.Cone Source)
    {a b} (p : D.Path a b) (s : Source) :
    D.pathMap p (c.projection a s) = c.projection b s := by
  induction p with
  | identity a => rfl
  | step e p hp =>
    change D.pathMap p (D.map e (c.projection _ s)) = _
    rw [c.commute e s,hp]

def Values := ∀ a, D.Object a

def Compatible (values : D.Values) : Prop :=
  ∀ {a b} (e : D.Arrow a b), D.map e (values a) = values b

def Cone.values {Source : Type x} (c : D.Cone Source) (s : Source) : D.Values :=
  fun a => c.projection a s

theorem Cone.values_compatible {Source : Type x} (c : D.Cone Source) (s : Source) :
    D.Compatible (Cone.values D c s) := by
  intro a b e
  exact c.commute e s

/-- Recovery of every active coordinate from one actual source point.
The source object and maps are retained, rather than replaced by a tag. -/
structure Realization (values : D.Values) where
  Source : Type v
  point : Source
  cone : D.Cone Source
  recover : ∀ a, cone.projection a point = values a

theorem Realization.compatible {values : D.Values} (r : D.Realization values) : D.Compatible values := by
  intro a b e
  rw [← r.recover a,← r.recover b]
  exact r.cone.commute e r.point

theorem no_realization_of_mismatch (values : D.Values) {a b} (e : D.Arrow a b)
    (h : D.map e (values a) ≠ values b) : ¬ Nonempty (D.Realization values) := by
  rintro ⟨r⟩
  exact h (Realization.compatible D r e)

theorem no_empty_source (values : D.Values) (r : D.Realization values) : Nonempty r.Source := ⟨r.point⟩

end Diagram
end PrimitiveStanding.SourceCone
