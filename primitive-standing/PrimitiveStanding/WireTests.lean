import PrimitiveStanding.GeneratedUses

/-! A non-last-factor contraction must reorder the actual tensor indices.
The result below is tr(diag(1,2))*diag(3,4), and nominal atom sorts cannot
be turned into one another by a structural wire isomorphism. -/
namespace PrimitiveStanding.WireTests
open Matrix TensorWires GeneratedUses
open scoped Kronecker
abbrev A := Shape.atom true
abbrev B := Shape.atom false
abbrev V (_ : Bool) := Fin 2

inductive G : Shape Bool → Shape Bool → Type where
  | datum : G (.tensor A B) (.tensor A B)

def interpretation : Interpretation V G := fun {a b} g => by
  cases g
  exact some ((!![1,0;0,2] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ !![3,0;0,4])

def firstFactorTrace : Use G B B :=
  .contract (.compose (.rewire (.swap B A))
    (.compose (.generator .datum) (.rewire (.swap A B))))

theorem first_factor_result : eval V interpretation firstFactorTrace =
    some (!![9,0;0,12] : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [firstFactorTrace,eval,interpretation,Option.map_some,Option.bind_some]
  let P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q => if p.swap = q then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,2]
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![3,0;0,4]
  change some (fun i j : Fin 2 => ∑ k : Fin 2,
    ((P * ((M ⊗ₖ N) * P)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i,k) (j,k)) = _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P,M,N,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Fin.sum_univ_succ]

theorem no_nominal_atom_conversion : ¬Nonempty (WireReindex.Iso A B) := by
  rintro ⟨e⟩
  have h := WireReindex.atoms_conserved e
  simp [WireReindex.atoms] at h

end PrimitiveStanding.WireTests
