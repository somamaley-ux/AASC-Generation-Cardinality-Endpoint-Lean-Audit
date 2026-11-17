import PrimitiveStanding.SharedMatrixPacket
import PrimitiveStanding.MatrixTransport
import PrimitiveStanding.Transport

/-! The exact intrinsic phase quotient at a fixed simple real diagonal A,
Section 4.2, Proposition 4.3. The Companion contract and exact source proof
were consulted. Weak equivalence below quantifies actual unitary matrices
fixing A; quotient equality is a theorem, not the definition of equivalence. -/
namespace PrimitiveStanding.PhysicalQuotient
open Matrix MatrixTransport ComplexConjugate
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
noncomputable section

def rephasing (θ : I → Phase) : Matrix.unitaryGroup I ℂ :=
  CoherentBoundary.phaseDiagonal (fun i => AddCircle.toCircle (-θ i))

theorem rephasing_action (θ : I → Phase) (c : Cochain I Phase) (d : I → ℝ) :
    act (rephasing θ) (rephasing θ) (UniformResponse.response c d) =
      UniformResponse.response (c + gradient θ) d := by
  change Matrix.diagonal (fun i => UniformResponse.phaseExp (-θ i)) * UniformResponse.response c d *
    (Matrix.diagonal (fun i => UniformResponse.phaseExp (-θ i))).conjTranspose = _
  rw [Matrix.diagonal_conjTranspose]
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.star_apply,Complex.star_def,
    ← UniformResponse.phaseExp_neg,neg_neg]
  by_cases hij : i = j
  · subst j
    simp only [UniformResponse.response_diagonal]
    have h : UniformResponse.phaseExp (-θ i) * UniformResponse.phaseExp (θ i) = 1 := by
      rw [← UniformResponse.phaseExp_add,neg_add_cancel,UniformResponse.phaseExp_zero]
    calc
      _ = (UniformResponse.phaseExp (-θ i) * UniformResponse.phaseExp (θ i)) * (d i : ℂ) := by ring
      _ = _ := by rw [h,one_mul]
  · rw [UniformResponse.response_offdiagonal c d hij,
      UniformResponse.response_offdiagonal (c+gradient θ) d hij,
      ← UniformResponse.phaseExp_add,← UniformResponse.phaseExp_add]
    congr 1
    dsimp [gradient]
    abel

theorem rephasing_commute (θ : I → Phase) (a : I → ℂ) :
    Commute (rephasing θ : Matrix I I ℂ) (Matrix.diagonal a) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

omit [DecidableEq I] in
theorem class_eq_iff_rephasing (c c' : Cochain I Phase) :
    phaseClass c = phaseClass c' ↔ ∃ θ : I → Phase, c' = c + gradient θ := by
  constructor
  · intro h
    have hz : phaseClass (c'-c) = 0 := by rw [map_sub,h,sub_self]
    obtain ⟨θ,hθ⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    refine ⟨θ,?_⟩
    rw [hθ]
    abel
  · rintro ⟨θ,rfl⟩
    exact (rephasing_class c θ).symm

def WeakEquivalent (a : I → ℂ) (d : I → ℝ) (c c' : Cochain I Phase) : Prop :=
  ∃ U : Matrix.unitaryGroup I ℂ, Commute (U : Matrix I I ℂ) (Matrix.diagonal a) ∧
    act U U (UniformResponse.response c d) = UniformResponse.response c' d

theorem fixed_occurrence (a : I → ℂ) (ha : Function.Injective a)
    (U : Matrix.unitaryGroup I ℂ) (hU : Commute (U : Matrix I I ℂ) (Matrix.diagonal a)) (i : I) :
    act U U (UniformResponse.occurrence i) = UniformResponse.occurrence i := by
  have hd := IntrinsicProjectors.commuting_matrix_diagonal a ha (U : Matrix I I ℂ) hU
  have hc : (U : Matrix I I ℂ) * UniformResponse.occurrence i =
      UniformResponse.occurrence i * (U : Matrix I I ℂ) := by
    rw [hd,IntrinsicProjectors.occurrence_diagonal,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact mul_comm _ _
  unfold act
  rw [hc,Matrix.mul_assoc,mul_adjoint,Matrix.mul_one]

theorem weak_iff_class (a : I → ℂ) (ha : Function.Injective a) (d : I → ℝ)
    (c c' : Cochain I Phase) : WeakEquivalent a d c c' ↔ phaseClass c = phaseClass c' := by
  constructor
  · rintro ⟨U,hU,hB⟩
    apply UniformResponse.loop_responses_faithful c c' d
    intro i j k _
    have hP := fixed_occurrence a ha U hU
    calc
      _ = Matrix.trace (act U U (UniformResponse.occurrence i * UniformResponse.response c d *
          UniformResponse.occurrence j * UniformResponse.response c d *
          UniformResponse.occurrence k * UniformResponse.response c d)) := (act_trace U _).symm
      _ = _ := by
        simp only [act_comp U U U,hP,hB]
  · intro h
    obtain ⟨θ,rfl⟩ := (class_eq_iff_rephasing c c').mp h
    exact ⟨rephasing θ,rephasing_commute θ a,rephasing_action θ c d⟩

omit [Fintype I] in
theorem response_neg (c : Cochain I Phase) (d : I → ℝ) :
    UniformResponse.response (-c) d = (UniformResponse.response c d).map conj := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp only [Matrix.map_apply,UniformResponse.response_offdiagonal _ _ h]
    change UniformResponse.phaseExp (-c.val i j) = _
    exact UniformResponse.phaseExp_neg _

def WeakCP (a : I → ℝ) (d : I → ℝ) (c : Cochain I Phase) : Prop :=
  ∃ U : Matrix.unitaryGroup I ℂ, Commute (U : Matrix I I ℂ)
    (Matrix.diagonal (fun i => (a i : ℂ))) ∧
    act U U (UniformResponse.response c d) = (UniformResponse.response c d).map conj

theorem weakCP_iff_double_zero (a : I → ℝ) (ha : Function.Injective a)
    (d : I → ℝ) (c : Cochain I Phase) : WeakCP a d c ↔ phaseClass c + phaseClass c = 0 := by
  unfold WeakCP
  rw [← response_neg]
  change WeakEquivalent (fun i => (a i : ℂ)) d c (-c) ↔ _
  have haC : Function.Injective (fun i => (a i : ℂ)) := Complex.ofReal_injective.comp ha
  rw [weak_iff_class (fun i => (a i : ℂ)) haC d c (-c),map_neg]
  exact eq_neg_iff_add_eq_zero

theorem weakCP_iff_not_live (a : I → ℝ) (ha : Function.Injective a)
    (d : I → ℝ) (c : Cochain I Phase) : WeakCP a d c ↔ ¬ Live (phaseClass c) := by
  rw [weakCP_iff_double_zero a ha d c]
  simp only [Live,not_not]

end
end PrimitiveStanding.PhysicalQuotient
