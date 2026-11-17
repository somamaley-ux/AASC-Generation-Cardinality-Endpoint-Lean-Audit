import PrimitiveStanding.PhysicalQuotient
import PrimitiveStanding.SharedMatrixPacket
import PrimitiveStanding.NumericalCharged
import PrimitiveStanding.PhysicalReceipt

/-! Theorem 4.2, exact §4 lines 153–162: response-level weak CP is
equivalent to independent right-sector CP intertwiners for the actual
invertible Dirac Yukawas. Nominal rectangular spaces are allowed in the
general bridge; the final theorem uses the source's displayed charts.
Companion final-dirac-cp-audit-contract.json consulted. -/
namespace PrimitiveStanding.DiracCP
open Matrix MatrixTransport ComplexConjugate
open scoped MatrixOrder ComplexOrder
noncomputable section
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem conjugate_gram (Y : Matrix A B ℂ) :
    Y.map conj * (Y.map conj).conjTranspose = (Y*Y.conjTranspose).map conj := by
  ext i j
  simp [Matrix.mul_apply,Matrix.map_apply,Matrix.conjTranspose_apply,map_sum]

theorem conjugate_invertible {Y : Matrix A B ℂ} (hY : InvertibleMap Y) :
    InvertibleMap (Y.map conj) := by
  obtain ⟨N,hN,hN'⟩ := hY
  refine ⟨N.map conj,?_,?_⟩
  · have he := congrArg (fun M : Matrix A A ℂ => M.map conj) hN
    convert he using 1
    · ext i j
      simp [Matrix.mul_apply,Matrix.map_apply,map_sum]
    · ext i j; simp [Matrix.one_apply]
  · have he := congrArg (fun M : Matrix B B ℂ => M.map conj) hN'
    convert he using 1
    · ext i j
      simp [Matrix.mul_apply,Matrix.map_apply,map_sum]
    · ext i j; simp [Matrix.one_apply]

/-- Equal transformed responses lift to an actual right-sector unitary.
The inverse is actual algebraic data; no dimension-only inference is used. -/
theorem lift_response (U : Matrix.unitaryGroup A ℂ) (Y Z : Matrix A B ℂ)
    (hZ : InvertibleMap Z)
    (h : act U U (Y*Y.conjTranspose) = Z*Z.conjTranspose) :
    ∃ V : Matrix.unitaryGroup B ℂ, act U V Y = Z := by
  obtain ⟨W,_,hW⟩ := hZ
  let T := (U : Matrix A A ℂ)*Y
  have hT : T*T.conjTranspose = Z*Z.conjTranspose := by
    simpa only [T,Matrix.conjTranspose_mul,Matrix.mul_assoc,act] using h
  let V := W*T
  have hV : V*V.conjTranspose = 1 := by
    calc
      _ = W*(T*T.conjTranspose)*W.conjTranspose := by simp only [V,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = W*(Z*Z.conjTranspose)*W.conjTranspose := by rw [hT]
      _ = (W*Z)*(W*Z).conjTranspose := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hW]; simp
  refine ⟨⟨V,Matrix.mem_unitaryGroup_iff.mpr hV⟩,?_⟩
  change T*V.conjTranspose = Z
  calc
    _ = (T*T.conjTranspose)*W.conjTranspose := by simp only [V,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (Z*Z.conjTranspose)*W.conjTranspose := by rw [hT]
    _ = Z*(W*Z).conjTranspose := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Z := by rw [hW]; simp

def YukawaCP (Y : Matrix A B ℂ) (Z : Matrix A C ℂ) : Prop :=
  ∃ (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (W : Matrix.unitaryGroup C ℂ), act U V Y = Y.map conj ∧ act U W Z = Z.map conj

def ResponseCP (Y : Matrix A B ℂ) (Z : Matrix A C ℂ) : Prop :=
  ∃ U : Matrix.unitaryGroup A ℂ, act U U (Y*Y.conjTranspose) = (Y*Y.conjTranspose).map conj ∧
    act U U (Z*Z.conjTranspose) = (Z*Z.conjTranspose).map conj

theorem yukawa_iff_response (Y : Matrix A B ℂ) (Z : Matrix A C ℂ)
    (hY : InvertibleMap Y) (hZ : InvertibleMap Z) : YukawaCP Y Z ↔ ResponseCP Y Z := by
  constructor
  · rintro ⟨U,V,W,hY,hZ⟩
    refine ⟨U,?_,?_⟩
    · rw [act_comp U V U,←act_adjoint,hY,conjugate_gram]
    · rw [act_comp U W U,←act_adjoint,hZ,conjugate_gram]
  · rintro ⟨U,hU,hU'⟩
    obtain ⟨V,hV⟩ := lift_response U Y (Y.map conj) (conjugate_invertible hY)
      (hU.trans (conjugate_gram Y).symm)
    obtain ⟨W,hW⟩ := lift_response U Z (Z.map conj) (conjugate_invertible hZ)
      (hU'.trans (conjugate_gram Z).symm)
    exact ⟨U,V,W,hV,hW⟩

theorem invariant_iff_commute (U : Matrix.unitaryGroup A ℂ) (H : Matrix A A ℂ) :
    act U U H = H ↔ Commute (U : Matrix A A ℂ) H := by
  constructor
  · intro h
    have he := congrArg (fun M => M*(U : Matrix A A ℂ)) h
    change (U : Matrix A A ℂ)*H*(U : Matrix A A ℂ).conjTranspose*U = H*U at he
    have hu : (U : Matrix A A ℂ).conjTranspose*U = 1 := Unitary.coe_star_mul_self U
    change (U : Matrix A A ℂ)*H = H*U
    simpa only [Matrix.mul_assoc,hu,Matrix.mul_one] using he
  · intro h
    change (U : Matrix A A ℂ)*H*(U : Matrix A A ℂ).conjTranspose = H
    have hu : (U : Matrix A A ℂ)*(U : Matrix A A ℂ).conjTranspose = 1 := Unitary.coe_mul_star_self U
    rw [h.eq,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem invertible_of_isUnit {Y : Matrix A A ℂ} (hY : IsUnit Y) : InvertibleMap Y := by
  obtain ⟨Y,rfl⟩ := hY
  exact ⟨↑Y⁻¹,by simp,by simp⟩

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- All admissible charged data of the displayed source construction. -/
theorem displayed_yukawa_cp (a : I → ℝ) (ha : ∀ i, 0 < a i) (hi : Function.Injective a)
    (d : I → ℝ) (hd : ∀ i, ((Fintype.card I-1 : ℕ) : ℝ) < d i) (c : Cochain I Phase) :
    YukawaCP (CFC.sqrt (Matrix.diagonal (fun i => (a i : ℂ))))
      (UniformResponse.yukawa c d) ↔ phaseClass c + phaseClass c = 0 := by
  have hA : (Matrix.diagonal (fun i => (a i : ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun i => by exact_mod_cast ha i)
  have hY : IsUnit (CFC.sqrt (Matrix.diagonal (fun i => (a i : ℂ)))) :=
    (CFC.isUnit_sqrt_iff _ hA.posSemidef.nonneg).mpr hA.isUnit
  rw [yukawa_iff_response _ _ (invertible_of_isUnit hY)
    (invertible_of_isUnit (UniformResponse.yukawa_isUnit c d hd))]
  have hR : ResponseCP (CFC.sqrt (Matrix.diagonal (fun i => (a i : ℂ))))
      (UniformResponse.yukawa c d) ↔ PhysicalQuotient.WeakCP a d c := by
    unfold ResponseCP PhysicalQuotient.WeakCP
    rw [SharedMatrixPacket.sqrt_response _ hA,UniformResponse.yukawa_response _ _ hd]
    have hc : (Matrix.diagonal (fun i => (a i : ℂ))).map conj = Matrix.diagonal (fun i => (a i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst j
        simp only [Matrix.map_apply,Matrix.diagonal_apply]
        exact Complex.conj_ofReal _
      · simp [h]
    rw [hc]
    apply exists_congr
    intro U
    rw [invariant_iff_commute]
  rw [hR]
  exact PhysicalQuotient.weakCP_iff_double_zero a hi d c

theorem uniform_yukawa_cp (c : Cochain I Phase) :
    YukawaCP (CFC.sqrt (SharedMatrixPacket.A (I := I)))
      (UniformResponse.yukawa c UniformResponse.chosenDiagonal) ↔ phaseClass c + phaseClass c = 0 :=
  displayed_yukawa_cp _ SharedMatrixPacket.upDiagonal_positive SharedMatrixPacket.upDiagonal_injective
    _ UniformResponse.chosenDiagonal_admissible c

theorem received_yukawa_cp (K : InheritedLicensing.Interface) {d : DirectComparison I}
    {q : PhaseQuotient I Phase} (r : PhysicalReceipt.Receipt K d q) :
    YukawaCP (CFC.sqrt (SharedMatrixPacket.A (I := I)))
      (UniformResponse.yukawa r.point.edges UniformResponse.chosenDiagonal) ↔ q+q = 0 := by
  rw [uniform_yukawa_cp,r.retainedPhase]

theorem numerical_yukawa_cp_violated :
    ¬YukawaCP (CFC.sqrt PacketAlgebra.A) (CFC.sqrt PacketAlgebra.B) := by
  intro h
  apply NumericalCharged.live
  have ha : ∀ i, 0 < NumericalCharged.a i := by
    intro i; fin_cases i <;> norm_num [NumericalCharged.a]
  apply (displayed_yukawa_cp NumericalCharged.a ha NumericalCharged.a_injective
    NumericalCharged.d NumericalCharged.d_admissible NumericalCharged.edges).mp
  simpa only [UniformResponse.yukawa,NumericalCharged.B_eq,←NumericalCharged.A_eq] using h
end
end PrimitiveStanding.DiracCP
