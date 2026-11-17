import PrimitiveStanding.FullAttachments

/-! Component meaning of the full attachment tensors, Section 4. The
coefficients are proved to be the conventional charged contraction
coefficients at arbitrary multiplicity, not merely given those names. -/
namespace PrimitiveStanding.AttachmentMeaning
open Matrix TypedReceiver FullAttachments GaugeReceiver ComplexConjugate
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem lepton_pair (a b : Fin 2) (x y : Copy .leptonLeft I) :
    (((a,x) : CarrierIndex I .leptonLeft) = (b,y)) ↔ a = b ∧ x = y := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

omit [Fintype I] [DecidableEq I] in
theorem quark_pair (a c : Fin 3) (b d : Fin 2) (x y : Copy .quarkLeft I) :
    (((a,b,x) : CarrierIndex I .quarkLeft) = (c,d,y)) ↔ a = c ∧ b = d ∧ x = y := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

omit [Fintype I] [DecidableEq I] in
theorem singlet_pair (s : Sector) (a c : Fin 3) (x y : Copy s I) :
    ((a,x) = (c,y)) ↔ a = c ∧ x = y := by
  simp only [Prod.mk.injEq]

omit [Fintype I] [DecidableEq I] in
theorem up_pair (a c : Fin 3) (x y : Copy .upRight I) :
    (((a,x) : CarrierIndex I .upRight) = (c,y)) ↔ a = c ∧ x = y := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

omit [Fintype I] [DecidableEq I] in
theorem down_pair (a c : Fin 3) (x y : Copy .downRight I) :
    (((a,x) : CarrierIndex I .downRight) = (c,y)) ↔ a = c ∧ x = y := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem charged_coefficient (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (b : Fin 2) (i : Copy .leptonLeft I) (h : ULift.{u} (Fin 2)) (j : Copy .chargedRight I) :
    FullAttachments.charged Y ⟨0⟩ ((b,i),h,j) = if b = h.down then Y i j else 0 := by
  rcases h with ⟨h⟩
  fin_cases b <;> fin_cases h <;>
    simp [FullAttachments.charged,basis,YukawaPacket.charged,
      YukawaContractions.leptonProjection,GaugeContractions.pairing,dotProduct,
      lepton_pair (I := I),mul_ite,eq_comm]

set_option maxHeartbeats 800000 in
theorem up_coefficient (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (a c : Fin 3) (b : Fin 2) (i : Copy .quarkLeft I) (h : ULift.{u} (Fin 2)) (j : Copy .upRight I) :
    FullAttachments.up Y ⟨0⟩ ((a,b,i),h,(c,j)) =
      if a = c then Y i j * epsilon (basis h.down) (basis b) else 0 := by
  rcases h with ⟨h⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases h <;>
    simp [FullAttachments.up,basis,YukawaPacket.up,YukawaContractions.upProjection,
      epsilon,GaugeContractions.pairing,dotProduct,quark_pair (I := I),up_pair (I := I),
      Fin.sum_univ_succ,mul_ite,eq_comm]

set_option maxHeartbeats 800000 in
theorem down_coefficient (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (a c : Fin 3) (b : Fin 2) (i : Copy .quarkLeft I) (h : ULift.{u} (Fin 2)) (j : Copy .downRight I) :
    FullAttachments.down Y ⟨0⟩ ((a,b,i),h,(c,j)) =
      if a = c ∧ b = h.down then Y i j else 0 := by
  rcases h with ⟨h⟩
  fin_cases a <;> fin_cases c <;> fin_cases b <;> fin_cases h <;>
    simp [FullAttachments.down,basis,YukawaPacket.down,YukawaContractions.downProjection,
      GaugeContractions.pairing,dotProduct,quark_pair (I := I),down_pair (I := I),
      Fin.sum_univ_succ,mul_ite,eq_comm]

theorem epsilon_expansion (h l : Fin 2 → ℂ) :
    ∑ b : Fin 2, ∑ k : Fin 2, epsilon (basis k) (basis b) * conj (l b) * conj (h k) =
      conj (epsilon h l) := by
  simp [Fin.sum_univ_succ,epsilon,basis]
  ring

def chargedEvaluation (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) (e : Copy .chargedRight I → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ b : Fin 2, ∑ k : Fin 2,
    FullAttachments.charged Y ⟨0⟩ ((b,i),⟨k⟩,j) * conj (l i b) * h k * e j

theorem charged_reconstruction (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) (e : Copy .chargedRight I → ℂ) :
    chargedEvaluation Y h l e = YukawaPacket.charged Y h l e := by
  simp only [chargedEvaluation,charged_coefficient,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [YukawaPacket.charged,YukawaContractions.leptonProjection,
    GaugeContractions.pairing,dotProduct,Pi.star_apply,Complex.star_def,
    map_sum,map_mul,Complex.conj_conj,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

def upEvaluation (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .upRight I → Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ a : Fin 3, ∑ b : Fin 2, ∑ k : Fin 2, ∑ c : Fin 3,
    FullAttachments.up Y ⟨0⟩ ((a,b,i),⟨k⟩,(c,j)) * conj (q i a b) * conj (h k) * r j c

theorem up_reconstruction (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .upRight I → Fin 3 → ℂ) : upEvaluation Y h q r = YukawaPacket.up Y h q r := by
  simp only [upEvaluation,up_coefficient,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [YukawaPacket.up,YukawaContractions.upProjection,
    GaugeContractions.pairing,dotProduct,Pi.star_apply,Complex.star_def]
  simp_rw [←epsilon_expansion]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro k _
  ring

def downEvaluation (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .downRight I → Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ a : Fin 3, ∑ b : Fin 2, ∑ k : Fin 2, ∑ c : Fin 3,
    FullAttachments.down Y ⟨0⟩ ((a,b,i),⟨k⟩,(c,j)) * conj (q i a b) * h k * r j c

theorem down_reconstruction (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .downRight I → Fin 3 → ℂ) : downEvaluation Y h q r = YukawaPacket.down Y h q r := by
  simp only [downEvaluation,down_coefficient,ite_and,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [YukawaPacket.down,YukawaContractions.downProjection,
    GaugeContractions.pairing,dotProduct,Pi.star_apply,Complex.star_def,
    map_sum,map_mul,Complex.conj_conj,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem epsilon_linear_expansion (h l : Fin 2 → ℂ) :
    ∑ b : Fin 2, ∑ k : Fin 2, epsilon (basis k) (basis b) * l b * h k = epsilon h l := by
  simp [Fin.sum_univ_succ,epsilon,basis]
  ring

def weinbergEvaluation (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ b₂ : Fin 2, ∑ k₂ : Fin 2, ∑ b₁ : Fin 2, ∑ k₁ : Fin 2,
    FullAttachments.weinberg κ ⟨0⟩ ((⟨k₁⟩,(b₁,i)),(⟨k₂⟩,(b₂,j))) *
      l i b₁ * h k₁ * l j b₂ * h k₂

omit [DecidableEq I] in
theorem weinberg_reconstruction (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) :
    weinbergEvaluation κ h l = GaugeContractions.weinberg κ h l := by
  unfold weinbergEvaluation GaugeContractions.weinberg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [←epsilon_linear_expansion h (l i),←epsilon_linear_expansion h (l j)]
  simp only [FullAttachments.weinberg,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b₂ _
  apply Finset.sum_congr rfl
  intro k₂ _
  apply Finset.sum_congr rfl
  intro b₁ _
  apply Finset.sum_congr rfl
  intro k₁ _
  ring

theorem up_gauge (Y : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .upRight I → Fin 3 → ℂ) :
    upEvaluation Y (GaugeContractions.higgsTransform g h)
      (fun i => YukawaContractions.quarkTransform g (q i))
      (fun j => YukawaContractions.chargedColour 4 g (r j)) = upEvaluation Y h q r := by
  rw [up_reconstruction,up_reconstruction]
  exact YukawaPacket.up_invariant Y g h q r

theorem down_gauge (Y : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (q : Copy .quarkLeft I → Fin 3 → Fin 2 → ℂ)
    (r : Copy .downRight I → Fin 3 → ℂ) :
    downEvaluation Y (GaugeContractions.higgsTransform g h)
      (fun i => YukawaContractions.quarkTransform g (q i))
      (fun j => YukawaContractions.chargedColour (-2) g (r j)) = downEvaluation Y h q r := by
  rw [down_reconstruction,down_reconstruction]
  exact YukawaPacket.down_invariant Y g h q r

theorem charged_gauge (Y : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) (r : Copy .chargedRight I → ℂ) :
    chargedEvaluation Y (GaugeContractions.higgsTransform g h)
      (fun i => GaugeContractions.leptonTransform g (l i))
      (fun j => character (-6) g * r j) = chargedEvaluation Y h l r := by
  rw [charged_reconstruction,charged_reconstruction]
  exact YukawaPacket.charged_invariant Y g h l r

omit [DecidableEq I] in
theorem weinberg_gauge (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) (g : Gauge)
    (h : Fin 2 → ℂ) (l : Copy .leptonLeft I → Fin 2 → ℂ) :
    weinbergEvaluation κ (GaugeContractions.higgsTransform g h)
      (fun i => GaugeContractions.leptonTransform g (l i)) = weinbergEvaluation κ h l := by
  rw [weinberg_reconstruction,weinberg_reconstruction]
  exact GaugeContractions.weinberg_gauge_invariant κ g h l

def Meanings (Yu : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (Yd : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (Ye : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) : Prop :=
  (∀ h q u, upEvaluation Yu h q u = YukawaPacket.up Yu h q u) ∧
  (∀ h q d, downEvaluation Yd h q d = YukawaPacket.down Yd h q d) ∧
  (∀ h l e, chargedEvaluation Ye h l e = YukawaPacket.charged Ye h l e) ∧
  (∀ h l, weinbergEvaluation κ h l = GaugeContractions.weinberg κ h l)

theorem all_meanings (Yu : Matrix (Copy .quarkLeft I) (Copy .upRight I) ℂ)
    (Yd : Matrix (Copy .quarkLeft I) (Copy .downRight I) ℂ)
    (Ye : Matrix (Copy .leptonLeft I) (Copy .chargedRight I) ℂ)
    (κ : Matrix (Copy .leptonLeft I) (Copy .leptonLeft I) ℂ) : Meanings Yu Yd Ye κ :=
  ⟨up_reconstruction Yu,down_reconstruction Yd,charged_reconstruction Ye,weinberg_reconstruction κ⟩

end
end PrimitiveStanding.AttachmentMeaning
