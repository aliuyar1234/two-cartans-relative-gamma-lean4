import Cartan.Assembly

/-! Testing arbitrary complex representatives of quotient projections. -/

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

/-- The nearest point on the real interval. -/
def clampRe (z : ℂ) : ℂ := (min 1 (max (-1) z.re) : ℝ)

theorem clampRe_cont : Continuous clampRe := by unfold clampRe; fun_prop

theorem clampRe_bound (z : ℂ) : ‖clampRe z‖ ≤ 1 := by
  rw [clampRe, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clampRe_le (z : ℂ) (r : ℝ) (hr : |r| ≤ 1) : ‖clampRe z - (r:ℂ)‖ ≤ ‖z - r‖ := by
  rw [clampRe, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply le_trans _ (Complex.abs_re_le_norm (z-r))
  rw [Complex.sub_re, Complex.ofReal_re]
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hh := abs_le.mp (le_refl |z.re - r|)
  rw [abs_le]
  rw [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem near_sign (z : ℂ) : ∃ r : ℝ, |r| = 1 ∧ (r : ℂ) * r = 1 ∧
    ‖z - (r:ℂ)‖ ≤ ‖z*z - 1‖ := by
  have he : z*z - 1 = (z-1)*(z+1) := by ring
  have hm : 2 ≤ ‖z-1‖ + ‖z+1‖ := by
    have h := norm_sub_le (z+1) (z-1)
    rw [show z+1-(z-1) = 2 by ring, show ‖(2:ℂ)‖ = 2 by norm_num] at h
    linarith
  rw [he, norm_mul]
  rcases le_total ‖z-1‖ ‖z+1‖ with h|h
  · refine ⟨1,by simp,by simp,?_⟩
    rw [Complex.ofReal_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
  · refine ⟨-1,by simp,by simp,?_⟩
    rw [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

theorem scalar_gap (p b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖1 - b * (p+p-1)‖ ≤ ‖b - clampRe (p+p-1)‖ + 1/4 + 64 * ‖p*p-p‖ ^ 2 := by
  let z := p+p-1
  obtain ⟨r,hr,hr2,h⟩ := near_sign z
  have he : 1 - b * z = (r - clampRe z) * (r:ℂ) + (clampRe z - b) * r + b * (r - z) := by
    linear_combination -hr2
  have hnorm : ‖(r:ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hr]
  have h₁ : ‖((r:ℂ) - clampRe z) * r‖ ≤ ‖z*z-1‖ := by
    rw [norm_mul, hnorm, mul_one, norm_sub_rev]
    exact (clampRe_le z r hr.le).trans h
  have h₂ : ‖(clampRe z - b) * r‖ = ‖b - clampRe z‖ := by
    rw [norm_mul, hnorm, mul_one, norm_sub_rev]
  have h₃ : ‖b * (r - z)‖ ≤ ‖z*z-1‖ := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans h
  have hd : ‖z*z-1‖ = 4 * ‖p*p-p‖ := by
    rw [show z*z-1 = 4*(p*p-p) by dsimp [z]; ring, norm_mul]
    norm_num
  change ‖1 - b*z‖ ≤ ‖b - clampRe z‖ + 1/4 + 64 * ‖p*p-p‖ ^ 2
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  nlinarith [sq_nonneg (8 * ‖p*p-p‖ - 1/2)]

end XLIX
