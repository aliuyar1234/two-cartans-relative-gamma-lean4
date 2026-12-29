import Cartan.BadStep

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]

def budget (n : ℕ) : ℝ := 1/4 - 1/(4 * 2^n)

theorem budget_nonneg (n : ℕ) : 0 ≤ budget n :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
    (by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]))

theorem budget_bound (n : ℕ) : budget n ≤ 1/4 := sub_le_self _ (by positivity)

def Witness (n : ℕ) (f : Stage I H) : Prop :=
  ∃ d : Cube I → I → ℂ, (∀ y, block H (d y) = f y) ∧
    (∀ y i, ‖d y i‖ ≤ 1) ∧ defect d (budget n)

omit [AddCommGroup H] in
theorem Witness.diagonal {n : ℕ} {f : Stage I H} (h : Witness n f) :
    f ∈ diagAlg (Cube I) (std I H) := by
  obtain ⟨d,hd,_⟩ := h
  exact mem_std.mpr fun y => ⟨d y, hd y⟩

omit [AddCommGroup H] in
theorem tr_block [Nonempty H] (v b : I → ℂ) :
    ntr (I × H) (block H v * block H v - block H b * block H v) =
      (Fintype.card I : ℂ)⁻¹ * ∑ i, (v i * v i - b i * v i) := by
  simp only [ntr, LinearMap.coe_mk, AddHom.coe_mk, block, diagonal_mul_diagonal,
    Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, diagonal_apply_eq, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_sum]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

omit [AddCommGroup H] in
theorem Witness.detect [Nonempty I] [Nonempty H] {n : ℕ} {b : Stage I H} (h : Witness n b)
    (v : Stage I H) (hv : v ∈ diagAlg (Cube I) (std I H)) (hs : IsSelfAdjoint v)
    (hn : ‖v‖ ≤ 1) :
    ∃ τ : Stage I H →ₗ[ℂ] ℂ, Tracial τ ∧ ‖τ (v*v - b*v)‖ ≤ 1/4 := by
  obtain ⟨d, hd, _, hdef⟩ := h
  choose g hg using mem_std.mp hv
  let a := Classical.arbitrary H
  have he (y : Cube I) (i : I) : g y i = v y (i,a) (i,a) := by rw [← hg, block_self]
  have hc (i : I) : Continuous fun y => g y i := by
    simp_rw [he]
    exact entry_cont v _ _
  have hr (y : Cube I) (i : I) : star (g y i) = g y i := by
    rw [he]
    exact congrArg (fun w : Stage I H => w y (i,a) (i,a)) hs.star_eq
  have hg' (y : Cube I) (i : I) : ‖g y i‖ ≤ 1 := by
    rw [he]
    exact ((v y).norm_apply_le_l2_opNorm _ _).trans ((v.norm_coe_le_norm y).trans hn)
  obtain ⟨x, hx⟩ := cube_obstruction hdef g hc hr hg'
  refine ⟨traceAt x, traceAt_tracial x, ?_⟩
  change ‖ntr (I × H) (v x * v x - b x * v x)‖ ≤ 1/4
  rw [← hd, ← hg, tr_block, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  exact hx.trans (mul_le_mul_of_nonneg_left (budget_bound _) (by positivity))

def ordinaryCount (n : ℕ) (J : Type) [Fintype J] := 16 * 2^n * Fintype.card J

abbrev Edges (n : ℕ) (J : Type) [Fintype J] := Fin (ordinaryCount n J) ⊕ J

def labels (n : ℕ) [Fintype J] (z : J → Cube I) : Edges n J → Option (Cube I) :=
  Sum.elim (fun _ => none) (fun j => some (z j))

theorem budget_step (n : ℕ) (L M : ℝ) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    (16 * 2^n * M) * (L * budget n) + M * (L * 2) ≤
      L * (16 * 2^n * M + M) * budget (n+1) := by
  have he : (16 * 2^n * M) * (L * budget n) + M * (L * 2) =
      L * (16 * 2^n * M) * budget (n+1) := by
    unfold budget
    rw [pow_succ]
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) hl) (budget_nonneg _)

theorem Witness.step [Fintype J] [DecidableEq J] {n : ℕ} {f : Stage I H} (hf : Witness n f)
    (z : J → Cube I) : Witness (n+1) (connect T (labels n z) f) := by
  obtain ⟨d,hd,hn,hdef⟩ := hf
  let g (y : Cube (Vis I H (Edges n J))) (p : Vis I H (Edges n J)) :=
    d (sample (labels n z) p.2 p.1.2 y) p.1.1
  refine ⟨g, fun y => (next_diagonal _ _ _ hd y).symm, fun y p => hn _ _, ?_⟩
  intro y
  let err (p : Vis I H (Edges n J)) := ‖g y p - coord y p‖
  have h₁ (e : Fin (ordinaryCount n J)) :
      ∑ p : I × W H, err (p,Sum.inl e) ≤ (Fintype.card (I × W H) : ℝ) * budget n := by
    rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card I : ℝ),
      mul_assoc]
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun w : W H => fun _ => hdef (slice (Sum.inl e : Edges n J) w y))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have h₂ (j : J) :
      ∑ p : I × W H, err (p,Sum.inr j) ≤ (Fintype.card (I × W H) : ℝ) * 2 := by
    have hu (p : I × W H) : err (p,Sum.inr j) ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (hn _ _) (coord_bound y _)).trans (by norm_num))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun p _ => hu p)
  change ∑ p, err p ≤ _
  rw [Fintype.sum_prod_type_right, Fintype.sum_sum_type]
  apply (add_le_add (Finset.sum_le_sum fun e _ => h₁ e) (Finset.sum_le_sum fun j _ => h₂ j)).trans
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  change ((Fintype.card (Fin (ordinaryCount n J))) : ℝ) *
      (Fintype.card (I × W H) * budget n) + (Fintype.card J : ℝ) * (Fintype.card (I × W H) * 2) ≤
    (Fintype.card ((I × W H) × (Fin (ordinaryCount n J) ⊕ J)) : ℝ) * budget (n+1)
  rw [Fintype.card_prod (α := I × W H), Fintype.card_sum, Fintype.card_fin, ordinaryCount]
  push_cast
  exact budget_step n _ _ (by positivity) (by positivity)

end XLIX
