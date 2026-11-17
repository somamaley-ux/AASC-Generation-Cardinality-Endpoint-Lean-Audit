import PrimitiveStanding.MatrixTransport

/-! Actual tensor-index contraction and its basis law, for Proposition 4.5.
The contracted factor has the same basis at its paired covariant and
contravariant ports; all other source/target bases remain independent. -/
namespace PrimitiveStanding.TensorContraction
open Matrix ComplexConjugate
open scoped Kronecker
noncomputable section
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]

def contract (M : Matrix (A × K) (B × K) ℂ) : Matrix A B ℂ :=
  fun i j => ∑ k, M (i,k) (j,k)

theorem column_pair (W : Matrix.unitaryGroup K ℂ) (r s : K) :
    ∑ k, W k r * conj (W k s) = if s = r then 1 else 0 := by
  have h := congrFun (congrFun (MatrixTransport.adjoint_mul W) s) r
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Matrix.one_apply,mul_comm] using h

theorem contract_transport (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (W : Matrix.unitaryGroup K ℂ) (M : Matrix (A × K) (B × K) ℂ) :
    contract (MatrixTransport.act (MatrixTransport.tensorFrame U W)
      (MatrixTransport.tensorFrame V W) M) = MatrixTransport.act U V (contract M) := by
  ext i j
  have hexpand : contract (MatrixTransport.act (MatrixTransport.tensorFrame U W)
      (MatrixTransport.tensorFrame V W) M) i j =
      ∑ k, ∑ q, ∑ s, ∑ p, ∑ r,
        ((U i p * W k r) * M (p,r) (q,s)) * (conj (V j q) * conj (W k s)) := by
    simp only [contract,MatrixTransport.act,MatrixTransport.tensorFrame,
      Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply,Complex.star_def,map_mul,Finset.sum_mul]
  rw [hexpand]
  calc
    _ = ∑ q, ∑ s, ∑ p, ∑ r, ∑ k,
        ((U i p * W k r) * M (p,r) (q,s)) * (conj (V j q) * conj (W k s)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = ∑ q, ∑ s, ∑ p, ∑ r,
        (U i p * M (p,r) (q,s) * conj (V j q)) * (if s = r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = (U i p * M (p,r) (q,s) * conj (V j q)) *
            (∑ k, W k r * conj (W k s)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [column_pair]
    _ = ∑ q, ∑ s, ∑ p, U i p * M (p,s) (q,s) * conj (V j q) := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    _ = MatrixTransport.act U V (contract M) i j := by
      simp only [MatrixTransport.act,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Complex.star_def,contract,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]

end
end PrimitiveStanding.TensorContraction
