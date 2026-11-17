import PrimitiveStanding.PhysicalReceipt

/-! Theorems 3.9,5.1–5.4: derived joint minimal architecture before matching.

The finite constructor is a lower bound on original adequacy; live
comparison is its necessary upper bound (Def.2.1's Omega). `Additional`
leaves all other realizations, including infinite ones, arbitrary. The
classification is proved for EVERY such extension, including the one
which grants adequacy to every infinite live carrier. Thus no finite
upper bound on physical realizations is inserted. The imported licensing
premise is exactly InheritedLicensing.Received, not a joint-receipt or
cardinality premise. No claim about dynamics of an infinite receiver is
needed or made by this architecture argument.

The role carrier is selected from the class of actual minimal adequate
completions. It is not defined as Fin 3 or as an individual-vertex orbit.
Theorem types retain Additional so this semantic extension is reviewable.
-/
namespace PrimitiveStanding.JointArchitecture
noncomputable section
universe u v
variable (K : InheritedLicensing.Interface.{v})

def FiniteData (I : Type u) (q : PhaseQuotient I Phase) :=
  Σ f : Fintype I, Σ d : DecidableEq I,
    letI := f
    letI := d
    PhysicalReceipt.Receipt K (completeComparison I) q

def construct {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    (licenses : InheritedLicensing.Received K) (q : PhaseQuotient I Phase) : FiniteData K I q :=
  ⟨inferInstance,inferInstance,
    PhysicalReceipt.construct K licenses (completeComparison I) (completeComparison_complete I) q⟩

abbrev Additional := (I : Type u) → PhaseQuotient I Phase → Prop

def Adequate (extra : Additional.{u}) {I : Type u} (q : PhaseQuotient I Phase) : Prop :=
  Live q ∧ (Nonempty (FiniteData K I q) ∨ extra I q)

def AdequateOn (extra : Additional.{u}) {I : Type u} (q : PhaseQuotient I Phase) (S : Set I) : Prop :=
  Adequate K extra (restrict (fun x : S => x.val) q)

def Minimal (extra : Additional.{u}) {I : Type u} (q : PhaseQuotient I Phase) : Prop :=
  Adequate K extra q ∧ ∀ S : Set I, S ⊂ Set.univ → ¬AdequateOn K extra q S

theorem finite_adequate {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
    (licenses : InheritedLicensing.Received K) (extra : Additional.{u})
    (q : PhaseQuotient I Phase) (hq : Live q) : Adequate K extra q :=
  ⟨hq,Or.inl ⟨construct K licenses q⟩⟩

theorem triangle_adequate {I : Type u} (licenses : InheritedLicensing.Received K)
    (extra : Additional.{u}) (q : PhaseQuotient I Phase) (a b c : I)
    (ht : triangleReader a b c q + triangleReader a b c q ≠ 0) :
    AdequateOn K extra q {a,b,c} := by
  classical
  have hfin : Set.Finite ({a,b,c} : Set I) := by simp
  letI : Fintype ({a,b,c} : Set I) := hfin.fintype
  letI : Nonempty ({a,b,c} : Set I) := ⟨⟨a,by simp⟩⟩
  exact finite_adequate K licenses extra _ (live_on_triple q ht)

theorem three_adequate {I : Type u} (licenses : InheritedLicensing.Received K)
    (extra : Additional.{u}) (q : PhaseQuotient I Phase) (hq : Live q)
    (hthree : ThreePositions I) : Adequate K extra q := by
  classical
  obtain ⟨e⟩ := hthree
  letI : Fintype I := Fintype.ofEquiv (Fin 3) e
  letI : Nonempty I := ⟨e 0⟩
  exact finite_adequate K licenses extra q hq

/-- The count follows from all proper-support tests and the proved
physical triangle constructor. Additional infinite realizations are open. -/
theorem minimal_iff {I : Type u} (licenses : InheritedLicensing.Received K)
    (extra : Additional.{u}) (q : PhaseQuotient I Phase) :
    Minimal K extra q ↔ Live q ∧ ThreePositions I := by
  classical
  constructor
  · intro hm
    have hq := hm.1.1
    obtain ⟨a,b,c,ht⟩ := (live_iff_triangle q).mp hq
    have hs : ({a,b,c} : Set I) = Set.univ := by
      by_contra hn
      exact hm.2 _ (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _,hn⟩)
        (triangle_adequate K licenses extra q a b c ht)
    refine ⟨hq,⟨Equiv.ofBijective (tripleMap a b c)
      ⟨tripleMap_injective (live_reader_distinct q ht),?_⟩⟩⟩
    intro x
    have hx : x ∈ ({a,b,c} : Set I) := hs.symm ▸ Set.mem_univ x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨hq,hthree⟩
    refine ⟨three_adequate K licenses extra q hq hthree,?_⟩
    intro S hS hA
    exact (three_minimal_live q hq hthree).2 S hS hA.1

structure Completion (extra : Additional.{u}) where
  Carrier : Type u
  phase : PhaseQuotient Carrier Phase
  minimal : Minimal K extra phase

def liftedWitness : PhaseQuotient (ULift.{u} (Fin 3)) Phase :=
  restrict ULift.down phaseWitness

theorem lifted_live : Live (liftedWitness.{u}) := by
  apply (live_iff_triangle _).mpr
  refine ⟨ULift.up 0,ULift.up 1,ULift.up 2,?_⟩
  simpa only [liftedWitness,reader_restrict,phaseWitness,triangleReader_class,
    singleEdge_triangle (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)]
    using quarterTurn_reversal_sensitive

def positiveCompletion (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :
    Completion K extra where
  Carrier := ULift.{u} (Fin 3)
  phase := liftedWitness
  minimal := (minimal_iff K licenses extra _).mpr ⟨lifted_live,⟨Equiv.ulift.symm⟩⟩

def template (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :
    Completion K extra := Classical.choice ⟨positiveCompletion K licenses extra⟩

abbrev Role (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :=
  (template K licenses extra).Carrier

theorem completion_three (licenses : InheritedLicensing.Received K)
    (extra : Additional.{u}) (c : Completion K extra) : ThreePositions c.Carrier :=
  ((minimal_iff K licenses extra c.phase).mp c.minimal).2

theorem template_three (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :
    ThreePositions (Role K licenses extra) := completion_three K licenses extra _

def roleCoordinate (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :
    Fin 3 ≃ Role K licenses extra := Classical.choice (template_three K licenses extra)

theorem template_card (licenses : InheritedLicensing.Received K) (extra : Additional.{u}) :
    Nat.card (Role K licenses extra) = 3 := three_positions_card (template_three K licenses extra)

theorem all_completions_isomorphic (licenses : InheritedLicensing.Received K)
    (extra : Additional.{u}) (a b : Completion K extra) : Nonempty (a.Carrier ≃ b.Carrier) := by
  obtain ⟨ea⟩ := completion_three K licenses extra a
  obtain ⟨eb⟩ := completion_three K licenses extra b
  exact ⟨ea.symm.trans eb⟩

end
end PrimitiveStanding.JointArchitecture
