import PrimitiveStanding.PhysicalSource

/-! Actual finite receiving expressions for the original pair, circuit and
boundary questions, Def.2.1 and Prop.4.5. These are expressions in the same
inventory as the gauge and bridge maps, not a second independent fit. -/
namespace PrimitiveStanding.ReceiverQuestions
open Matrix TypedReceiver TensorWires GeneratedUses ReceiverInventory
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def response : Use (Generator I) (mult .quarkLeft) (mult .quarkLeft) :=
  .compose (.generator .down) (.adjoint (.generator .down))

def pair (i j : Copy .quarkLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.generator (.quarkProjector i)) response)
    (.generator (.quarkProjector j))) response)

def loop (i j k : Copy .quarkLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.compose (.compose
    (.generator (.quarkProjector i)) response) (.generator (.quarkProjector j)))
      response) (.generator (.quarkProjector k))) response)

def boundary (ℓ E : ℝ) (i j : Copy .leptonLeft I) : Use (Generator I) .unit .unit :=
  .trace (.compose (.compose (.compose (.generator (.leptonProjector j))
    (.generator (.propagation ℓ E))) (.generator (.leptonProjector i)))
      (.adjoint (.generator (.propagation ℓ E))))

theorem response_eval (p : PhysicalSource.Point I) :
    eval (Space I) (PhysicalSource.inventory p) response = some
      (displayedMap .quarkLeft .quarkLeft
        (UniformResponse.response p.edges UniformResponse.chosenDiagonal)) := by
  simp only [response,eval,PhysicalSource.inventory,interpret,Option.bind_some,Option.map_some,
    downYukawa_response p.edges _ UniformResponse.chosenDiagonal_admissible]

omit [Fintype I] in
theorem occurrence_display (s : Sector) (i : I) :
    UniformResponse.occurrence (Copy.position (s := s) i) =
      displayedMap s s (UniformResponse.occurrence i) := by
  ext j k
  cases j with | position j =>
    cases k with | position k =>
      simp [UniformResponse.occurrence,Matrix.single,displayedMap,displayEquiv]

omit [DecidableEq I] in
theorem displayed_trace (s : Sector) (M : Matrix I I ℂ) :
    Matrix.trace (displayedMap s s M) = Matrix.trace M := by
  change (∑ i : Copy s I, M (displayEquiv s I i) (displayEquiv s I i)) = ∑ i, M i i
  exact Equiv.sum_comp (displayEquiv s I) (fun i => M i i)

theorem pair_eval (p : PhysicalSource.Point I) (i j : I) (hij : i ≠ j) :
    eval (Space I) (PhysicalSource.inventory p) (pair (.position i) (.position j)) =
      some (fun _ _ => (1 : ℂ)) := by
  simp only [pair,response,eval,PhysicalSource.inventory,interpret,
    Option.bind_some,Option.map_some,
    downYukawa_response p.edges _ UniformResponse.chosenDiagonal_admissible]
  rw [occurrence_display,occurrence_display,HiggsBridge.displayedMap_mul,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,displayed_trace,
    UniformResponse.pair_trace _ _ i j hij]

theorem loop_eval (p : PhysicalSource.Point I) (i j k : I)
    (hd : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    eval (Space I) (PhysicalSource.inventory p) (loop (.position i) (.position j) (.position k)) =
      some (fun _ _ => UniformResponse.phaseExp (triangleReader i j k (phaseClass p.edges))) := by
  simp only [loop,response,eval,PhysicalSource.inventory,interpret,
    Option.bind_some,Option.map_some,
    downYukawa_response p.edges _ UniformResponse.chosenDiagonal_admissible]
  rw [occurrence_display,occurrence_display,occurrence_display,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,
    HiggsBridge.displayedMap_mul,HiggsBridge.displayedMap_mul,displayed_trace,
    UniformResponse.triangle_trace _ _ hd,triangleReader_class]

theorem boundary_eval (p : PhysicalSource.Point I) (hp : PhysicalSource.Admitted p)
    (ℓ E : ℝ) (hE : 0 < E) (i j : Copy .leptonLeft I) :
    eval (Space I) (PhysicalSource.inventory p) (boundary ℓ E i j) = some
      (fun _ _ => CoherentBoundary.readout (CoherentBoundary.propagationTime p.mu ℓ E) i j) := by
  simp only [boundary,eval,PhysicalSource.inventory,interpret,
    if_pos (show 0 < E ∧ 0 < p.mu from ⟨hE,hp.2.1⟩),Option.bind_some,Option.map_some]
  rfl

theorem boundary_bad_energy (p : PhysicalSource.Point I) (ℓ E : ℝ) (hE : E ≤ 0)
    (i j : Copy .leptonLeft I) :
    eval (Space I) (PhysicalSource.inventory p) (boundary ℓ E i j) = none := by
  simp only [boundary,eval,PhysicalSource.inventory,interpret,
    if_neg (fun h : 0 < E ∧ 0 < p.mu => (not_lt_of_ge hE) h.1),
    Option.map_some,Option.bind_some,Option.map_none,Option.bind_none]

end
end PrimitiveStanding.ReceiverQuestions
