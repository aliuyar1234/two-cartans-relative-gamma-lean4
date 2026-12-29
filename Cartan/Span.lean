import Cartan.Sections

/-! A direct Fourier expansion of continuous sections in normalizing sections. -/
noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {X I H R : Type} [TopologicalSpace X] [Fintype I] [Fintype H] [Fintype R]
    [DecidableEq I] [DecidableEq H] [DecidableEq R] [AddCommGroup H]

def wave (k l : I × H) (χ : AddChar H ℂ) : Mat (I × H) :=
  Matrix.of fun r s =>
    if r.1 = k.1 ∧ s.1 = l.1 ∧ s.2 = r.2 + (l.2 - k.2) then χ (r.2 - k.2) else 0

omit [Fintype I] [Fintype H] in
theorem wave_mono (k l : I × H) (χ : AddChar H ℂ) (c : ℂ) : MonoBlock (c • wave k l χ) := by
  refine ⟨Equiv.swap k.1 l.1, fun i => if i = k.1 then c * χ (-k.2) else 0,
    fun _ => l.2 - k.2, fun _ => χ, ?_⟩
  intro i x j y
  by_cases hi : i = k.1
  · subst i
    simp [wave, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_ite, mul_comm]
    split <;> ring
  · simp [wave, hi]

omit [Fintype I] in
theorem wave_sum (k l : I × H) (c : ℂ) :
    ∑ χ : AddChar H ℂ, ((Fintype.card H : ℂ)⁻¹ * c) • wave k l χ = Matrix.single k l c := by
  obtain ⟨i,x⟩ := k
  obtain ⟨j,y⟩ := l
  ext ⟨m,s⟩ ⟨n,t⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wave, Matrix.of_apply, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum,
    AddChar.sum_apply_eq_ite, sub_eq_zero, Matrix.single_apply, Prod.mk.injEq]
  by_cases hs : s = x
  · subst s
    rw [show x + (y - x) = y by abel]
    have hc : (Fintype.card H : ℂ)⁻¹ * c * Fintype.card H = c := by
      rw [mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
    simp only [ite_true, hc, and_true]
    simp [eq_comm]
  · simp [hs, Ne.symm hs]

theorem matrix_expansion (f : Mat (I × H)) :
    ∑ k, ∑ l, ∑ χ : AddChar H ℂ, ((Fintype.card H : ℂ)⁻¹ * f k l) • wave k l χ = f := by
  simp only [wave_sum]
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

theorem monomial_span (U : Change R (I × H)) (f : Sect X R) :
    f ∈ Submodule.span ℂ (monomials X U) := by
  let g : Sect X (I × H) :=
    ⟨fun x => U.iso (f x), (StarAlgEquiv.isometry U.iso).continuous.comp f.continuous⟩
  let v (k l : I × H) (χ : AddChar H ℂ) : Sect X R :=
    ⟨fun x => U.iso.symm (((Fintype.card H : ℂ)⁻¹ * g x k l) • wave k l χ),
      (StarAlgEquiv.isometry U.iso.symm).continuous.comp
        ((continuous_const.mul (entry_cont g k l)).smul continuous_const)⟩
  have he : f = ∑ k, ∑ l, ∑ χ : AddChar H ℂ, v k l χ := by
    apply ContinuousMap.ext
    intro x
    have h := matrix_expansion (g x)
    apply (show Function.Injective (fun a => U.iso a) from U.iso.injective)
    change g x = U.iso (evalAt x (∑ k, ∑ l, ∑ χ, v k l χ))
    simp only [map_sum]
    have hx (k l : I × H) (χ : AddChar H ℂ) :
        U.iso (evalAt x (v k l χ)) = ((Fintype.card H : ℂ)⁻¹ * g x k l) • wave k l χ :=
      U.iso.apply_symm_apply _
    simp only [hx]
    exact h.symm
  rw [he]
  refine Submodule.sum_mem _ (fun k _ => Submodule.sum_mem _ fun l _ =>
    Submodule.sum_mem _ fun χ _ => Submodule.subset_span ?_)
  intro x
  change MonoBlock (U.iso (U.iso.symm _))
  rw [U.iso.apply_symm_apply]
  exact wave_mono _ _ _ _

end XLIX
