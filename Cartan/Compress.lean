import Cartan.Sections
import GroupApproximation.Analysis.LIXSimplicityInstance

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX
open scoped Matrix Matrix.Norms.L2Operator

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def cols (e : I ↪ J) : Matrix J I ℂ := Matrix.of fun j i => if j = e i then 1 else 0

omit [DecidableEq I] [Fintype I] in
theorem sandwich (e : I ↪ J) (a : Mat J) : (cols e)ᴴ * a * cols e = a.submatrix e e := by
  ext i j
  simp [Matrix.mul_apply, cols, ite_mul, apply_ite]

omit [Fintype I] in
theorem cols_one (e : I ↪ J) : (cols e)ᴴ * cols e = 1 := by
  have he := sandwich e 1
  rw [Matrix.mul_one] at he
  rw [he]
  ext i j
  simp [Matrix.one_apply]

theorem cols_norm [Nonempty I] (e : I ↪ J) : ‖cols e‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (cols e)
  rw [cols_one, norm_one] at h
  nlinarith [norm_nonneg (cols e)]

theorem sub_bound [Nonempty I] (e : I ↪ J) (a : Mat J) : ‖a.submatrix e e‖ ≤ ‖a‖ := by
  rw [← sandwich]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [cols_norm, mul_one]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose, cols_norm, one_mul]

theorem diag_block_bound [Nonempty I] (f : J → Mat I) (j : J) :
    ‖f j‖ ≤ ‖blockDiagonal f‖ := by
  let e : I ↪ (I × J) := ⟨fun i => (i,j), fun _ _ h => congrArg Prod.fst h⟩
  have he : (blockDiagonal f).submatrix e e = f j := by
    ext i k
    exact blockDiagonal_apply_eq f i k j
  exact he ▸ sub_bound e (blockDiagonal f)

theorem full_of_entry [TopologicalSpace X] [CompactSpace X]
    (a : Sect X I) (i j : I) (c : ℂ) (hc : c ≠ 0) (he : ∀ x, a x i j = c) : IsFull a := by
  intro ε hε
  let e := Fintype.equivFin I
  let u (k : I) : Sect X I := ContinuousMap.const X (Matrix.single k i c⁻¹)
  let v (k : I) : Sect X I := ContinuousMap.const X (Matrix.single j k 1)
  have heq : ∑ k, u k * a * v k = 1 := by
    apply ContinuousMap.ext
    intro x
    change evalAt x (∑ k, u k * a * v k) = (1 : Mat I)
    rw [map_sum]
    have hterm (k : I) : evalAt x (u k * a * v k) = Matrix.single k k 1 := by
      change Matrix.single k i c⁻¹ * a x * Matrix.single j k 1 = _
      rw [Matrix.single_mul_mul_single, he, inv_mul_cancel₀ hc, mul_one]
    simp only [hterm]
    exact (Matrix.sum_single_eq_diagonal (fun _ : I => (1 : ℂ))).trans Matrix.diagonal_one
  refine ⟨Fintype.card I, fun k => u (e.symm k), fun k => v (e.symm k), ?_⟩
  rw [Equiv.sum_comp e.symm (fun k => u k * a * v k), heq, sub_self, norm_zero]
  exact hε

end XLIX
