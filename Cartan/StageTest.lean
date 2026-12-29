import Cartan.ScalarTest

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

section
variable {A : Type} [CStarAlgebra A]

def gap (b p : A) := 1 - b * (p+p-1)

def squareError (p : A) := star (p*p-p) * (p*p-p)

theorem gap_map {C : Type} [CStarAlgebra C] (φ : A →⋆ₐ[ℂ] C) (b p : A) :
    φ (gap b p) = gap (φ b) (φ p) := by
  simp only [gap, map_sub, map_mul, map_one, map_add]

theorem squareError_map {C : Type} [CStarAlgebra C] (φ : A →⋆ₐ[ℂ] C) (p : A) :
    φ (squareError p) = squareError (φ p) := by
  simp only [squareError, map_sub, map_mul, map_star]

end

omit [Fintype I] [Fintype H] in
theorem star_block' (v : I → ℂ) : star (block H v) = block H (fun i => star (v i)) := by
  ext ⟨i,u⟩ ⟨j,t⟩
  simp [block, Matrix.star_apply, Matrix.diagonal_apply, eq_comm, apply_ite]
  split <;> simp_all

theorem tr_block_base [Nonempty H] (v : I → ℂ) :
    ntr (I × H) (block H v) = (Fintype.card I : ℂ)⁻¹ * ∑ i, v i := by
  simp only [ntr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type, block_self, Fintype.card_prod, Nat.cast_mul, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem tr_gap [Nonempty H] (v b : I → ℂ) :
    ntr (I × H) (gap (block H b) (block H v)) =
      (Fintype.card I : ℂ)⁻¹ * ∑ i, (1 - b i * (v i+v i-1)) := by
  have he : gap (block H b) (block H v) = block H (fun i => 1 - b i * (v i+v i-1)) := by
    unfold gap block
    rw [← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_sub,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  rw [he, tr_block_base]

theorem tr_error [Nonempty H] (v : I → ℂ) :
    ‖ntr (I × H) (squareError (block H v))‖ =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖v i * v i - v i‖ ^ 2 := by
  have he : block H v * block H v - block H v = block H (fun i => v i * v i - v i) := by
    simp only [block, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
  rw [squareError, he, star_block']
  have hm (a b : I → ℂ) : block H a * block H b = block H (fun i => a i * b i) :=
    Matrix.diagonal_mul_diagonal _ _
  rw [hm, tr_block_base, norm_mul, norm_inv, Complex.norm_natCast]
  simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

theorem Witness.test_arbitrary [Nonempty I] [Nonempty H] {n : ℕ} {b : Stage I H}
    (h : Witness n b) (p : Stage I H) (hp : p ∈ diagAlg (Cube I) (std I H)) :
    ∃ τ : Stage I H →ₗ[ℂ] ℂ, Tracial τ ∧
      ‖τ (gap b p)‖ ≤ 1/2 + 64 * ‖τ (squareError p)‖ := by
  obtain ⟨d,hd,hn,hdef⟩ := h
  choose v hv using mem_std.mp hp
  let a := Classical.arbitrary H
  have he (y : Cube I) (i : I) : v y i = p y (i,a) (i,a) := by rw [← hv, block_self]
  have hc (i : I) : Continuous fun y => v y i := by
    simp_rw [he]
    exact entry_cont p _ _
  let f (y : Cube I) (i : I) := clampRe (v y i+v y i-1)
  obtain ⟨x,hx⟩ := cube_match f
    (fun i => clampRe_cont.comp (((hc i).add (hc i)).sub continuous_const))
    (fun y i => by simp [f,clampRe]) (fun y i => clampRe_bound _)
  have heach (i : I) : ‖1 - d x i * (v x i + v x i - 1)‖ ≤
      ‖d x i - coord x i‖ + 1/4 + 64 * ‖v x i * v x i - v x i‖ ^ 2 := by
    rw [← hx i]
    exact scalar_gap _ _ (hn _ _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => heach i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Finset.mul_sum] at hsum
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨traceAt x, traceAt_tracial x, ?_⟩
  change ‖ntr (I × H) (gap (b x) (p x))‖ ≤ 1/2 + 64 * ‖ntr (I × H) (squareError (p x))‖
  rw [← hd, ← hv, tr_gap, tr_error, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ hi]
  refine (norm_sum_le _ _).trans (hsum.trans ?_)
  have hbd := (hdef x).trans (mul_le_mul_of_nonneg_left (budget_bound n) hi.le)
  rw [mul_add (Fintype.card I : ℝ), mul_left_comm (Fintype.card I : ℝ) 64,
    mul_inv_cancel_left₀ hi.ne']
  linarith

end XLIX
