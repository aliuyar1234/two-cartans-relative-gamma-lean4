import Cartan.Change

/-! The auxiliary matrix representation at the point evaluations.
A finite abelian group and its characters give the Weyl basis. -/
noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

abbrev W (H : Type) [AddCommGroup H] := H × AddChar H ℂ

namespace Bell
variable {I H : Type} [DecidableEq I] [Fintype I] [AddCommGroup H] [Fintype H] [DecidableEq H]

def label (H : Type) [AddCommGroup H] [Fintype H] : H ≃ AddChar H ℂ :=
  Fintype.equivOfCardEq AddChar.card_eq.symm

def raw (I H : Type) [DecidableEq I] [AddCommGroup H] [Fintype H] [DecidableEq H] :
    Matrix ((I × H) × W H) ((I × W H) × H) ℂ :=
  Matrix.of fun r c =>
    if r.1.1 = c.1.1 ∧ r.1.2 = c.1.2.1 + r.2.1 ∧ r.2.2 = label H c.2
    then c.1.2.2 r.2.1 else 0

theorem right_mul (f : Mat (I × H)) (i j : I) (x t : H) (η : AddChar H ℂ)
    (b : H) (ψ : AddChar H ℂ) (v : H) :
    (blockDiagonal (fun _ : W H => f) * raw I H) ((i,x),(t,η)) ((j,(b,ψ)),v) =
      if η = label H v then f (i,x) (j,b+t) * ψ t else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp [raw, Fintype.sum_prod_type, ite_and, mul_ite]

theorem raw_formula (f : Mat (I × H)) (i j : I) (a b : H) (χ ψ : AddChar H ℂ) (u v : H) :
    ((raw I H)ᴴ * blockDiagonal (fun _ : W H => f) * raw I H)
      ((i,(a,χ)),u) ((j,(b,ψ)),v) =
      if u = v then ∑ t : H, conj (χ t) * (f (i,a+t) (j,b+t) * ψ t) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, right_mul]
  simp [raw, ite_and, ite_mul, apply_ite, Finset.sum_ite_irrel, @eq_comm H v u]
  split <;> tauto

omit [DecidableEq H] in
theorem orthogonal (χ ψ : AddChar H ℂ) :
    ∑ t : H, conj (χ t) * ψ t = if χ = ψ then (Fintype.card H : ℂ) else 0 := by
  have he (t : H) : conj (χ t) * ψ t = (ψ - χ) t := by
    rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, mul_comm]
  simp only [he, AddChar.sum_eq_ite, sub_eq_zero, eq_comm]
theorem raw_left :
    (raw I H)ᴴ * raw I H = (Fintype.card H : ℂ) • (1 : Mat ((I × W H) × H)) := by
  ext ⟨⟨i, a, χ⟩, u⟩ ⟨⟨j, b, ψ⟩, v⟩
  have he := raw_formula (1 : Mat (I × H)) i j a b χ ψ u v
  have h1 : blockDiagonal (fun _ : W H => (1 : Mat (I × H))) = 1 := blockDiagonal_one
  rw [h1, Matrix.mul_one] at he
  rw [he]
  by_cases hu : u = v
  · subst v
    by_cases hi : i = j
    · subst j
      by_cases ha : a = b
      · subst b
        simp [Matrix.one_apply, orthogonal, mul_ite]
      · simp [ha]
    · simp [hi]
  · simp [hu]

def factor (H : Type) [Fintype H] : ℂ := ((Real.sqrt (Fintype.card H) : ℝ) : ℂ)⁻¹

theorem factor_norm (H : Type) [Fintype H] [Nonempty H] :
    star (factor H) * factor H = (Fintype.card H : ℂ)⁻¹ := by
  rw [factor, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

def U (I H : Type) [DecidableEq I] [AddCommGroup H] [Fintype H] [DecidableEq H] :=
  factor H • raw I H

theorem unitary_left : (U I H)ᴴ * U I H = 1 := by
  rw [U, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    factor_norm, raw_left, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

def change (I H : Type) [DecidableEq I] [Fintype I] [AddCommGroup H] [Fintype H]
    [DecidableEq H] : Change ((I × H) × W H) ((I × W H) × H) where
  U := U I H
  left := unitary_left
  right := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp; ring)).mp unitary_left

theorem formula (f : Mat (I × H)) (i j : I) (a b : H) (χ ψ : AddChar H ℂ) (u v : H) :
    (change I H).act (blockDiagonal (fun _ : W H => f)) ((i,(a,χ)),u) ((j,(b,ψ)),v) =
      if u = v then (Fintype.card H : ℂ)⁻¹ *
        ∑ t : H, conj (χ t) * (f (i,a+t) (j,b+t) * ψ t) else 0 := by
  simp only [Change.act, change, U, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, raw_formula]
  rw [← mul_assoc, mul_comm (factor H), factor_norm]
  split <;> simp

end Bell
end XLIX
