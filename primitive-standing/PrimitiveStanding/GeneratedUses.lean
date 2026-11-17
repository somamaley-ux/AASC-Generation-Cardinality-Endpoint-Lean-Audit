import PrimitiveStanding.TensorWires
import PrimitiveStanding.TensorContraction
import PrimitiveStanding.WireReindex

/-! Finite typed uses with actual partial interpretation, Proposition 4.5.
The generator interpretation is a partial matrix from the one fixed packet;
transport is defined by the actual source/target actions. Its covariance
is proved by induction, never stored as a certificate field. -/
namespace PrimitiveStanding.GeneratedUses
open Matrix TensorWires
open scoped Kronecker
universe u v w
noncomputable section
variable {S : Type v} (V : S → Type u) [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
variable (G : Shape S → Shape S → Type w)

inductive Use : Shape S → Shape S → Type (max v w) where
  | generator {a b} (g : G a b) : Use a b
  | identity (a) : Use a a
  | failure (a b) : Use a b
  | mismatch {a b c d} (f : Use a b) (g : Use c d) (bad : b ≠ c) : Use a d
  | compose {a b c} (f : Use a b) (g : Use b c) : Use a c
  | tensor {a b c d} (f : Use a b) (g : Use c d) : Use (.tensor a c) (.tensor b d)
  | adjoint {a b} (f : Use a b) : Use b a
  | inverse {a b} (f : Use a b) : Use b a
  | trace {a} (f : Use a a) : Use .unit .unit
  | contract {a b k} (f : Use (.tensor a k) (.tensor b k)) : Use a b
  | cup (a) : Use (.tensor a (.dual a)) .unit
  | rewire {a b} (e : WireReindex.Iso a b) : Use a b

variable {G}
abbrev Interpretation (G : Shape S → Shape S → Type w) :=
  ∀ {a b}, G a b → Option (Matrix (Index V a) (Index V b) ℂ)

def eval (K : Interpretation V G) : ∀ {a b}, Use G a b →
    Option (Matrix (Index V a) (Index V b) ℂ)
  | _,_,.generator g => K g
  | _,_,.identity _ => some 1
  | _,_,.failure _ _ => none
  | _,_,.mismatch _ _ _ => none
  | _,_,.compose f g => (eval K f).bind (fun M => (eval K g).map (fun N => M*N))
  | _,_,.tensor f g => (eval K f).bind (fun M => (eval K g).map (fun N => M ⊗ₖ N))
  | _,_,.adjoint f => (eval K f).map Matrix.conjTranspose
  | _,_,.inverse f => (eval K f).bind MatrixTransport.inverse
  | _,_,.trace f => (eval K f).map (fun M => fun _ _ => Matrix.trace M)
  | _,_,.contract f => (eval K f).map TensorContraction.contract
  | _,_,.cup a => some (TensorWires.cup V a)
  | _,_,.rewire e => some (WireReindex.matrix (WireReindex.equiv V e))

def transport (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) (K : Interpretation V G) :
    Interpretation V G := fun {a b} g => (K g).map
      (MatrixTransport.act (frame V U a) (frame V U b))

theorem eval_transport (U : ∀ s, Matrix.unitaryGroup (V s) ℂ)
    (K : Interpretation V G) {a b} (e : Use G a b) :
    eval V (transport V U K) e = (eval V K e).map
      (MatrixTransport.act (frame V U a) (frame V U b)) := by
  induction e with
  | generator g => rfl
  | identity a => simp only [eval,Option.map_some,MatrixTransport.act_identity]
  | failure a b => rfl
  | mismatch f g bad _ _ => rfl
  | @compose a b c f g hf hg =>
    simp only [eval,hf,hg]
    cases hM : eval V K f <;> cases hN : eval V K g <;>
      simp [← MatrixTransport.act_comp]
  | @tensor a b c d f g hf hg =>
    simp only [eval,hf,hg]
    cases hM : eval V K f <;> cases hN : eval V K g <;>
      simp [frame,← MatrixTransport.act_tensor]
  | @adjoint a b f hf =>
    simp only [eval,hf]
    cases hM : eval V K f <;> simp [MatrixTransport.act_adjoint]
  | @inverse a b f hf =>
    simp only [eval,hf]
    cases hM : eval V K f <;> simp [MatrixTransport.inverse_act]
  | @trace a f hf =>
    simp only [eval,hf]
    cases hM : eval V K f <;>
      simp only [Option.map_none,Option.map_some,MatrixTransport.act_trace]
    change some (fun _ _ => Matrix.trace _) = some (MatrixTransport.act 1 1 (fun _ _ => Matrix.trace _))
    simp only [MatrixTransport.act,Submonoid.coe_one,Matrix.conjTranspose_one,
      Matrix.one_mul,Matrix.mul_one]
  | @contract a b k f hf =>
    simp only [eval,hf]
    cases hM : eval V K f with
    | none => rfl
    | some M =>
      simp only [Option.map_some]
      congr 1
      exact TensorContraction.contract_transport (frame V U a) (frame V U b) (frame V U k) M
  | cup a =>
    simp only [eval,Option.map_some,TensorWires.cup_natural]
  | rewire e =>
    simp only [eval,Option.map_some,WireReindex.natural]

theorem failure_preserved (U : ∀ s, Matrix.unitaryGroup (V s) ℂ)
    (K : Interpretation V G) {a b} (e : Use G a b) :
    eval V (transport V U K) e = none ↔ eval V K e = none := by
  rw [eval_transport]
  simp

/-- A mismatched composition records failure in the intended outer type;
the test is on nominal source/target shapes, not their dimensions. -/
def checkedCompose {a b c d : Shape S} (f : Use G a b) (g : Use G c d) : Use G a d := by
  classical
  exact if h : b = c then .compose f (h.symm ▸ g) else .mismatch f g h

theorem mismatch_fails (K : Interpretation V G) {a b c d : Shape S}
    (f : Use G a b) (g : Use G c d) (h : b ≠ c) :
    eval V K (checkedCompose f g) = none := by
  classical
  simp only [checkedCompose,dif_neg h,eval]

/-- Each record retains its typed expression and its actual successful or
failed evaluation. History extension never replaces any previous entry. -/
abbrev Event (G : Shape S → Shape S → Type w) :=
  Σ a b : Shape S, Use G a b × Option (Matrix (Index V a) (Index V b) ℂ)

def record (K : Interpretation V G) {a b} (e : Use G a b) : Event V G :=
  ⟨a,b,e,eval V K e⟩

def append (h : List (Event V G)) (e : Event V G) := h ++ [e]

omit [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] in
theorem append_retains (h : List (Event V G)) (e : Event V G) : h <+: append V h e :=
  ⟨[e],rfl⟩

def transportEvent (U : ∀ s, Matrix.unitaryGroup (V s) ℂ) (e : Event V G) : Event V G :=
  ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.map (MatrixTransport.act (frame V U e.1) (frame V U e.2.1))⟩

theorem record_transport (U : ∀ s, Matrix.unitaryGroup (V s) ℂ)
    (K : Interpretation V G) {a b} (e : Use G a b) :
    record V (transport V U K) e = transportEvent V U (record V K e) := by
  simp only [record,transportEvent,eval_transport]

theorem history_transport_append (U : ∀ s, Matrix.unitaryGroup (V s) ℂ)
    (h : List (Event V G)) (e : Event V G) :
    (append V h e).map (transportEvent V U) =
      append V (h.map (transportEvent V U)) (transportEvent V U e) := by
  simp only [append,List.map_append,List.map_cons,List.map_nil]

end
end PrimitiveStanding.GeneratedUses
