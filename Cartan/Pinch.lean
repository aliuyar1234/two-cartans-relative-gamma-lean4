import Cartan.Span

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {X I H R : Type} [TopologicalSpace X] [Fintype I] [Fintype H] [Fintype R]
    [DecidableEq I] [DecidableEq H] [DecidableEq R]

def off (a : Mat (I × H)) : Mat (I × H) :=
  Matrix.of fun r s => if r.1 = s.1 then 0 else a r s

def code (i : I) : I → ZMod 2 := fun j => if i = j then 1 else 0

omit [Fintype I] in
theorem code_inj : Function.Injective (code (I := I)) := by
  intro i j h
  by_contra hn
  have ht := congrFun h i
  simp [code, Ne.symm hn] at ht

def twist (H : Type) [DecidableEq H] (ψ : AddChar (I → ZMod 2) ℂ) : Mat (I × H) :=
  block H (fun i => ψ (code i))

theorem twist_bound (ψ : AddChar (I → ZMod 2) ℂ) : ‖twist H ψ‖ ≤ 1 := by
  rw [twist, block, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact (ψ.norm_apply _).le

theorem twist_comm (a : Mat (I × H)) (ψ : AddChar (I → ZMod 2) ℂ) (i j : I × H) :
    ((a * twist H ψ - twist H ψ * a) * star (twist H ψ)) i j =
      a i j - a i j * ψ (code i.1 - code j.1) := by
  have hs : star (twist H ψ) = block H (fun i => conj (ψ (code i))) := by
    ext ⟨k,x⟩ ⟨l,y⟩
    by_cases h : k = l
    · subst l; by_cases he : x = y <;> simp [twist, block_apply, he, Ne.symm]
    · simp [twist, block_apply, h, Ne.symm h]
  rw [hs]
  simp only [twist, block, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul]
  have hc : ψ (code j.1) * conj (ψ (code j.1)) = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  rw [sub_mul, mul_assoc, hc, mul_one, sub_eq_add_neg (code i.1) (code j.1), AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  ring

theorem off_bound (a : Mat (I × H)) {δ : ℝ} (h :
    ∀ d : I → ℂ, ‖block H d‖ ≤ 1 → ‖a * block H d - block H d * a‖ ≤ δ) : ‖off a‖ ≤ δ := by
  let G := I → ZMod 2
  let f (ψ : AddChar (I → ZMod 2) ℂ) :=
    (a * twist H ψ - twist H ψ * a) * star (twist H ψ)
  have he : ∑ ψ, f ψ = (Fintype.card G : ℂ) • off a := by
    ext i j
    simp only [Matrix.sum_apply, f, twist_comm, Finset.sum_sub_distrib,
      ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, code_inj.eq_iff,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, AddChar.card_eq, Matrix.smul_apply,
      off, Matrix.of_apply, smul_eq_mul]
    split <;> simp [G, mul_comm]
  have hb (ψ) : ‖f ψ‖ ≤ δ := by
    have hu := twist_bound (H := H) ψ
    have hs : ‖star (twist H ψ)‖ ≤ 1 := by rw [norm_star]; exact hu
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans (h _ hu))
  have hs : ‖∑ ψ, f ψ‖ ≤ ∑ _ : AddChar G ℂ, δ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => hb ψ)
  rw [he, norm_smul, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    AddChar.card_eq] at hs
  exact le_of_mul_le_mul_left hs (by exact_mod_cast Fintype.card_pos)

omit [Fintype I] in
theorem off_pin [Subsingleton H] [Nonempty H] (a : Mat (I × H)) : off a = a - pin a := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have e := Subsingleton.elim u v
  subst v
  by_cases h : i = j
  · subst j
    have he : av a i = a (i,u) (i,u) := by
      unfold av
      have hh : (fun x : H => a (i,x) (i,x)) = fun _ => a (i,u) (i,u) :=
        funext fun x => by rw [Subsingleton.elim x u]
      rw [hh]
      exact av_const _
    simp [off, pin, he]
  · simp [off, pin, block_apply, h]

theorem off_detect [CompactSpace X] (U : Change R (I × H)) (a : Sect X R) (δ : ℝ)
    (h : ∀ u ∈ diagAlg X U, ‖u‖ ≤ 1 → ‖a * u - u * a‖ ≤ δ) (x : X) :
    ‖off (U.iso (a x))‖ ≤ δ := by
  apply off_bound
  intro d hd
  let v : Sect X R := ContinuousMap.const X (U.iso.symm (block H d))
  have hv : v ∈ diagAlg X U := mem_diag.mpr fun _ => ⟨d, (U.iso.apply_symm_apply _).symm⟩
  have hn : ‖v‖ ≤ 1 := (v.norm_le zero_le_one).mpr fun _ =>
    (U.symm.norm_act _).trans_le hd
  have he : ‖U.act ((a * v - v * a) x)‖ ≤ δ :=
    (U.norm_act _).trans_le (((a * v - v * a).norm_coe_le_norm x).trans (h v hv hn))
  change ‖U.iso (a x * U.iso.symm (block H d) - U.iso.symm (block H d) * a x)‖ ≤ δ at he
  rwa [map_sub, map_mul, map_mul, U.iso.apply_symm_apply] at he

end XLIX
