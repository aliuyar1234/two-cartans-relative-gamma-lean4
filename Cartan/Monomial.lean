import Cartan.Block

/-! Block monomials with a translation and a character on each internal fibre. -/
noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H J K : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]

def fiberPerm (σ : Equiv.Perm I) (ρ : I → Equiv.Perm J) : Equiv.Perm (I × J) where
  toFun p := (σ p.1, ρ p.1 p.2)
  invFun q := (σ.symm q.1, (ρ (σ.symm q.1)).symm q.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def MonoBlock (f : Mat (I × H)) : Prop :=
  ∃ (σ : Equiv.Perm I) (c : I → ℂ) (b : I → H) (χ : I → AddChar H ℂ),
    ∀ i x j y, f (i,x) (j,y) = if j = σ i ∧ y = x + b i then c i * χ i x else 0

omit [Fintype I] in
theorem MonoBlock.star_mem {f : Mat (I × H)} (h : MonoBlock f) : MonoBlock (star f) := by
  obtain ⟨σ,c,b,χ,h⟩ := h
  refine ⟨σ.symm, fun j => conj (c (σ.symm j)) * χ (σ.symm j) (b (σ.symm j)),
    fun j => - b (σ.symm j), fun j => -χ (σ.symm j), ?_⟩
  intro j y i x
  simp only [Matrix.star_apply, h, σ.eq_symm_apply, @eq_comm I j (σ i)]
  by_cases hi : σ i = j
  · subst j
    simp only [Equiv.symm_apply_apply, true_and, AddChar.neg_apply, ← sub_eq_add_neg]
    by_cases he : y = x + b i
    · subst y
      simp only [ite_true, add_sub_cancel_right, Complex.star_def, map_mul]
      rw [mul_assoc, ← AddChar.map_add_eq_mul, show b i + -(x + b i) = -x by abel,
        AddChar.map_neg_eq_conj]
    · have hne : x ≠ y - b i := fun e => he (eq_sub_iff_add_eq.mp e).symm
      simp [he, hne]
  · simp [hi]

theorem MonoBlock.conj {f : Mat (I × H)} (h : MonoBlock f) (d : I → ℂ) :
    ∃ r : I → ℂ, f * block H d * star f = block H r := by
  obtain ⟨σ,c,b,χ,h⟩ := h
  refine ⟨fun i => c i * d (σ i) * conj (c i), ?_⟩
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, block_apply]
  simp only [block, Matrix.mul_diagonal, Matrix.star_apply, h, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hi : i = j
  · subst j
    by_cases hx : x = y
    · subst y
      simp only [ite_true, Complex.star_def, map_mul]
      have hχ : χ i x * conj (χ i x) = 1 := by
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
          AddChar.map_zero_eq_one]
      calc
        _ = (c i * d (σ i) * conj (c i)) * (χ i x * conj (χ i x)) := by ring
        _ = _ := by rw [hχ, mul_one]
    · simp [hx]
  · simp [hi]

end XLIX
