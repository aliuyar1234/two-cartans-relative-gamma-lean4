import Cartan.Monomial

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I]

def reveal (f : Mat (I × H)) : Mat ((I × W H) × H) :=
  (Bell.change I H).act (blockDiagonal fun _ : W H => f)

theorem reveal_block (d : I → ℂ) :
    reveal (block H d) = block H (fun p : I × W H => d p.1) := by
  ext ⟨⟨i,a,χ⟩,u⟩ ⟨⟨j,b,ψ⟩,v⟩
  rw [reveal, Bell.formula, block_apply]
  by_cases hu : u = v
  · subst v
    by_cases hi : i = j
    · subst j
      by_cases ha : a = b
      · subst b
        have et (t : H) : conj (χ t) * (d i * ψ t) = d i * (conj (χ t) * ψ t) :=
          mul_left_comm _ _ _
        simp only [ite_true, block_apply, true_and, et, ← Finset.mul_sum, Bell.orthogonal]
        by_cases hχ : χ = ψ
        · subst ψ
          simp only [ite_true, true_and]
          rw [mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]
        · simp [hχ]
      · simp [block_apply, ha]
    · simp [block_apply, hi]
  · simp [hu]

theorem reveal_self (f : Mat (I × H)) (p : I × W H) (u v : H) :
    reveal f (p,u) (p,v) = if u = v then av f p.1 else 0 := by
  obtain ⟨i, a, χ⟩ := p
  rw [reveal, Bell.formula, av]
  congr 1
  apply congrArg ((Fintype.card H : ℂ)⁻¹ * ·)
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  have he : conj (χ x) * χ x = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one]
  rw [mul_left_comm, he, mul_one]
  rfl

theorem reveal_diag (f : Mat (I × H)) :
    pin (reveal f) = reveal (pin f) := by
  rw [pin, pin, reveal_block]
  congr 1
  funext p
  simp only [av, reveal_self, ite_true]
  exact av_const _

omit [Fintype I] [DecidableEq I] [DecidableEq H] in
theorem twist_sum (c : ℂ) (a : H) (η χ ψ : AddChar H ℂ) :
    (Fintype.card H : ℂ)⁻¹ * ∑ t : H, conj (χ t) * (c * η (a+t) * ψ t) =
       if ψ = χ - η then c * η a else 0 := by
  have he (t : H) : conj (χ t) * (c * η (a+t) * ψ t) =
      (c * η a) * (conj (χ t) * (ψ + η) t) := by
    rw [AddChar.map_add_eq_mul, AddChar.add_apply]
    ring
  simp only [he, ← Finset.mul_sum, Bell.orthogonal, eq_sub_iff_add_eq, @eq_comm (AddChar H ℂ) χ (ψ+η)]
  split
  · rw [mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one]
  · simp

theorem MonoBlock.reveal_mem {f : Mat (I × H)} (h : MonoBlock f) : MonoBlock (reveal f) := by
  obtain ⟨σ,c,b,η,h⟩ := h
  let ρ (i : I) := Equiv.prodCongr (Equiv.addRight (b i)) (Equiv.subRight (η i))
  refine ⟨fiberPerm σ ρ, fun p => c p.1 * η p.1 p.2.1, fun _ => 0, fun _ => 0, ?_⟩
  rintro ⟨i,a,χ⟩ u ⟨j,d,ψ⟩ v
  rw [reveal, Bell.formula]
  have hp : (fiberPerm σ ρ) (i,a,χ) = (σ i, a + b i, χ - η i) := rfl
  simp only [h, hp, Prod.mk.injEq, AddChar.zero_apply, add_zero, mul_one]
  by_cases hu : u = v
  · subst v
    by_cases hj : j = σ i
    · subst j
      by_cases hd : d = a + b i
      · subst d
        simp only [add_right_comm a (b i), ite_true, true_and, and_true, twist_sum]
      · have hh (t : H) : d + t ≠ a + t + b i := by
          rw [add_right_comm a t]; exact fun e => hd (add_right_cancel e)
        simp [hh, hd]
    · simp [hj]
  · simp [hu, Ne.symm hu]

end XLIX
