import PrimitiveStanding.GeneralCapacity
import PrimitiveStanding.GeneralEnrichment
import PrimitiveStanding.P0Reception
import PrimitiveStanding.EndpointTests

/-! Regression: SOME-support reception need not receive EVERY live
triangle; adequate infinite carriers remain allowed; conservative
enrichment is relative to actual readers, not just the count reader. -/
namespace PrimitiveStanding.GeneralManuscriptTests
open GeneralJoint
noncomputable section

def One : Target.{0} ℤ := fun I q => Live q ∧ ∃ a b c : I, triangleReader a b c q = 1

def qOne : PhaseQuotient (Fin 3) ℤ := phaseClass (singleEdge 0 1 (by decide) 1)
def qTwo : PhaseQuotient (Fin 3) ℤ := phaseClass (singleEdge 0 1 (by decide) 2)

theorem qOne_reader : triangleReader 0 1 2 qOne = 1 := by
  simp only [qOne,triangleReader_class,
    singleEdge_triangle (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)]

theorem qOne_live : Live qOne := (live_iff_triangle _).mpr ⟨0,1,2,by rw [qOne_reader]; norm_num⟩
theorem qTwo_live : Live qTwo := (live_iff_triangle _).mpr ⟨0,1,2,by
  simp only [qTwo,triangleReader_class,
    singleEdge_triangle (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)]; norm_num⟩

theorem some_reception : Reception One := by
  refine ⟨fun _ h => h.1,?_,⟨Fin 3,qOne,qOne_live,0,1,2,qOne_reader⟩⟩
  intro I q ha
  obtain ⟨a,b,c,hr⟩ := ha.2
  have ht : triangleReader a b c q + triangleReader a b c q ≠ 0 := by rw [hr]; norm_num
  let f := tripleMap a b c
  have hf : Function.Injective f := tripleMap_injective (live_reader_distinct q ht)
  let e := Equiv.ofInjective f hf
  have hreader : triangleReader (e 0) (e 1) (e 2) (restrict (fun s : Set.range f => s.val) q) = 1 := by
    simpa [reader_restrict,e,f,tripleMap] using hr
  have hl : Live (restrict (fun s : Set.range f => s.val) q) :=
    (live_iff_triangle _).mpr ⟨e 0,e 1,e 2,by rw [hreader]; norm_num⟩
  exact ⟨Set.range f,three_minimal_live _ hl ⟨e⟩,hl,e 0,e 1,e 2,hreader⟩

theorem not_uniform_reception : ¬GeneralTemplate.Uniform One := by
  intro h
  obtain ⟨a,b,c,hr⟩ := (h.receives qTwo (three_minimal_live _ qTwo_live ⟨Equiv.refl _⟩)).2
  have hd (i j : Fin 3) : (singleEdge (0 : Fin 3) 1 (by decide) (2 : ℤ)).val i j =
      2*(singleEdge (0 : Fin 3) 1 (by decide) (1 : ℤ)).val i j := by
    dsimp only [singleEdge]
    split_ifs <;> norm_num
  have ht : triangleReader a b c qTwo = 2*triangleReader a b c qOne := by
    change (singleEdge (0 : Fin 3) 1 (by decide) (2 : ℤ)).val a b +
      (singleEdge (0 : Fin 3) 1 (by decide) (2 : ℤ)).val b c +
      (singleEdge (0 : Fin 3) 1 (by decide) (2 : ℤ)).val c a =
      2*((singleEdge (0 : Fin 3) 1 (by decide) (1 : ℤ)).val a b +
        (singleEdge (0 : Fin 3) 1 (by decide) (1 : ℤ)).val b c +
        (singleEdge (0 : Fin 3) 1 (by decide) (1 : ℤ)).val c a)
    rw [hd a b,hd b c,hd c a]
    ring
  rw [ht] at hr
  omega

theorem exact_weak_package : Minimal One qOne ↔ ThreePositions (Fin 3) :=
  GeneralJoint.minimal_iff_three One some_reception qOne ⟨qOne_live,0,1,2,qOne_reader⟩

def infinite : PhaseQuotient ℕ ℤ := phaseClass (singleEdge 0 1 (by decide) 1)

theorem infinite_adequate : One ℕ infinite := by
  have hr : triangleReader 0 1 2 infinite = 1 := by
    simp only [infinite,triangleReader_class,
      singleEdge_triangle (a := (0 : ℕ)) (b := 1) (c := 2) (by decide)]
  exact ⟨(live_iff_triangle _).mpr ⟨0,1,2,by rw [hr]; norm_num⟩,0,1,2,hr⟩

theorem infinite_cardinal_lower : (3 : Cardinal) ≤ Cardinal.mk ℕ :=
  GeneralJoint.adequate_lower One some_reception infinite infinite_adequate

theorem infinite_not_minimal : ¬Minimal One infinite := by
  intro h
  have ht := (GeneralJoint.minimal_iff_three One some_reception _ infinite_adequate).mp h
  obtain ⟨e⟩ := ht
  letI : Finite ℕ := Finite.of_equiv (Fin 3) e
  exact not_finite ℕ

theorem primitive_reader_factors : ∃ k : Unit → ℕ, (fun _ : Bool => 3) = k ∘ (fun _ => ()) :=
  ⟨fun _ => 3,rfl⟩

theorem extra_reader_does_not_factor :
    ¬∃ k : Unit → Bool, (fun b : Bool => b) = k ∘ (fun _ => ()) := by
  rintro ⟨k,hk⟩
  have ht := congrFun hk true
  have hf := congrFun hk false
  have he : true = false := ht.trans hf.symm
  cases he

theorem p0_minimum_with_infinite_extension :
    (∃ (I : Type) (q : PhaseQuotient I Phase),
      SourceCorrespondence.WitnessAdequate EndpointTests.testLicensing EndpointTests.permissiveModels q ∧
        Cardinal.mk I = 3) ∧
    ∀ (I : Type) (q : PhaseQuotient I Phase),
      SourceCorrespondence.WitnessAdequate EndpointTests.testLicensing EndpointTests.permissiveModels q →
        (3 : Cardinal) ≤ Cardinal.mk I :=
  P0Reception.least_cost EndpointTests.testLicensing EndpointTests.received EndpointTests.permissiveModels

end
end PrimitiveStanding.GeneralManuscriptTests
