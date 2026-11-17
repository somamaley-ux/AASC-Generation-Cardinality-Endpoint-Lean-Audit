import PrimitiveStanding.ReaderDescent

/-! Following Prop.6.7, DOI 22877229 p.24, exact TeX §6 lines 240–251.
The quotient by the whole independently specified original-use profile is
constructed. Its descended value is unique without selecting a primitive
representative. Companion final-profile-audit-contract.json consulted. -/
namespace PrimitiveStanding.UseProfileDescent
noncomputable section
universe u v w x
variable {E : Type u} {P : Type v} {Q : Type w} {Y : Q → Type x}

def profileSetoid (read : ∀ q, P → Y q) : Setoid P where
  r p p' := ∀ q, read q p = read q p'
  iseqv := ⟨fun _ _ => rfl,fun h q => (h q).symm,fun h h' q => (h q).trans (h' q)⟩

abbrev Profile (read : ∀ q, P → Y q) := Quotient (profileSetoid read)

def profile (read : ∀ q, P → Y q) (p : P) : Profile read := Quotient.mk _ p

def reader (read : ∀ q, P → Y q) (q : Q) : Profile read → Y q :=
  Quotient.lift (read q) (fun _ _ h => h q)

theorem reader_profile (read : ∀ q, P → Y q) (q : Q) (p : P) :
    reader read q (profile read p) = read q p := rfl

theorem profile_eq (read : ∀ q, P → Y q) (p p' : P) :
    profile read p = profile read p' ↔ ∀ q, read q p = read q p' :=
  ⟨Quotient.exact,fun h => @Quotient.sound P (profileSetoid read) p p' h⟩

theorem unique_profile_descent (Z : E → P → Prop) (read : ∀ q, P → Y q)
    (constant : ∀ q, ReaderDescent.FibreConstant Z (read q)) :
    ∃! h : ReaderDescent.Admitted Z → Profile read,
      ReaderDescent.Conserves Z (profile read) h := by
  apply ReaderDescent.exists_unique_descent
  intro e p p' hp hp'
  exact Quotient.sound (fun q => constant q e p p' hp hp')

theorem profile_descent_iff (Z : E → P → Prop) (read : ∀ q, P → Y q) :
    (∃ h : ReaderDescent.Admitted Z → Profile read,
      ReaderDescent.Conserves Z (profile read) h) ↔
      ∀ q, ReaderDescent.FibreConstant Z (read q) := by
  constructor
  · rintro ⟨h,hc⟩ q e p p' hp hp'
    let a : ReaderDescent.Admitted Z := ⟨e,p,hp⟩
    exact (Quotient.exact ((hc a p hp).symm.trans (hc a p' hp'))) q
  · intro h
    obtain ⟨f,hf,_⟩ := unique_profile_descent Z read h
    exact ⟨f,hf⟩

theorem descended_readers (Z : E → P → Prop) (read : ∀ q, P → Y q)
    (h : ReaderDescent.Admitted Z → Profile read)
    (hc : ReaderDescent.Conserves Z (profile read) h) (q : Q) :
    ReaderDescent.Conserves Z (read q) (reader read q ∘ h) := by
  intro e p hp
  change reader read q (h e) = _
  rw [hc e p hp,reader_profile]
end
end PrimitiveStanding.UseProfileDescent
