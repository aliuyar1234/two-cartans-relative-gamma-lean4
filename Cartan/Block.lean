import Cartan.Bell

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator ComplexOrder

variable {I H J : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

def block (H : Type) [DecidableEq H] (d : I → ℂ) : Mat (I × H) :=
  Matrix.diagonal fun p => d p.1

def av (a : Mat (I × H)) (i : I) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ x, a (i,x) (i,x)

def pin (a : Mat (I × H)) := block H (av a)

omit [Fintype I] [Fintype H] in
theorem block_apply (d : I → ℂ) (i j : I) (x y : H) :
    block H d (i,x) (j,y) = if i = j ∧ x = y then d i else 0 := by
  simp [block, Matrix.diagonal_apply, Prod.mk.injEq]

omit [Fintype I] [Fintype H] in
@[simp] theorem block_self (d : I → ℂ) (i : I) (x : H) : block H d (i,x) (i,x) = d i :=
  Matrix.diagonal_apply_eq _ _

omit [Fintype I] [DecidableEq I] [DecidableEq H] in
theorem av_const [Nonempty H] (c : ℂ) :
    (Fintype.card H : ℂ)⁻¹ * ∑ _x : H, c = c := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, inv_mul_cancel_left₀ (by
    exact_mod_cast Fintype.card_ne_zero)]

omit [Fintype I] in
@[simp] theorem av_block [Nonempty H] (d : I → ℂ) : av (block H d) = d := by
  funext i
  simp only [av, block_self, av_const]

omit [Fintype I] in
@[simp] theorem pin_block [Nonempty H] (d : I → ℂ) : pin (block H d) = block H d := by
  rw [pin, av_block]

theorem av_le (a : Mat (I × H)) (i : I) : ‖av a i‖ ≤ ‖a‖ := by
  by_cases hem : Nonempty H
  · have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [av, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun x _ => a.norm_apply_le_l2_opNorm (i,x) (i,x))
  · have : IsEmpty H := not_nonempty_iff.mp hem
    simp [av]

theorem pin_le (a : Mat (I × H)) : ‖pin a‖ ≤ ‖a‖ := by
  rw [pin, block, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun p => av_le a p.1

def pinLinear : Mat (I × H) →ₗ[ℂ] Mat (I × H) where
  toFun := pin
  map_add' a b := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [pin, block_apply, Matrix.add_apply, av, Finset.sum_add_distrib, mul_add]
    split <;> simp
  map_smul' c a := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [pin, block_apply, av, ← Finset.mul_sum, mul_ite, mul_left_comm]

theorem trace_pin [Nonempty H] (a : Mat (I × H)) : (pin a).trace = a.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, pin, block_self]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, av, mul_inv_cancel_left₀
    (by exact_mod_cast Fintype.card_ne_zero)]

def ntr (J : Type) [Fintype J] : Mat J →ₗ[ℂ] ℂ where
  toFun a := (Fintype.card J : ℂ)⁻¹ * a.trace
  map_add' a b := by rw [Matrix.trace_add, mul_add]
  map_smul' c a := by rw [Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem ntr_tracial [Fintype J] [DecidableEq J] [Nonempty J] : Tracial (ntr J) := by
  have hc : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Fintype.card J : ℂ)⁻¹ * (1 : Mat J).trace = 1
    rw [Matrix.trace_one, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  · intro a
    change ‖(Fintype.card J : ℂ)⁻¹ * a.trace‖ ≤ ‖a‖
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc, Matrix.trace]
    simp only [Matrix.diag_apply]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => a.norm_apply_le_l2_opNorm i i)
  · intro a b
    exact congrArg ((Fintype.card J : ℂ)⁻¹ * ·) (Matrix.trace_mul_comm a b)
  · intro a
    change 0 ≤ (Fintype.card J : ℂ)⁻¹ * (star a * a).trace
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_mul_self_nonneg _

end XLIX
