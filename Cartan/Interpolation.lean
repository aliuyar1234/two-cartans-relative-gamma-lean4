import Cartan.SampleCP

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

variable {n : ℕ} {J : Type} [Fintype J]

def interp (w : J → C((levels n).X, ℝ)) : Values n J →ₗ[ℂ] system n where
  toFun a := ⟨fun y => ∑ j, (w j y : ℂ) • a j, by fun_prop⟩
  map_add' a b := by
    apply ContinuousMap.ext
    intro y
    change ∑ j, (w j y : ℂ) • (a j + b j) =
      (∑ j, (w j y : ℂ) • a j) + ∑ j, (w j y : ℂ) • b j
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    apply ContinuousMap.ext
    intro y
    change ∑ j, (w j y : ℂ) • c • a j = c • ∑ j, (w j y : ℂ) • a j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem convex_bound
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Values n J) (c : ℝ) (h : ∀ j, w j ≠ 0 → ‖a j‖ ≤ c) :
    ‖∑ j, (w j : ℂ) • a j‖ ≤ c := by
  calc
    _ ≤ ∑ j, ‖(w j : ℂ) • a j‖ := norm_sum_le _ _
    _ ≤ ∑ j, w j * c := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j)]
      by_cases hj : w j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left (h _ hj) (hw j)
    _ = c := by rw [← Finset.sum_mul, hs, one_mul]

theorem interp_contract (w : J → C((levels n).X, ℝ)) (hw : ∀ j y, 0 ≤ w j y)
    (hs : ∀ y, ∑ j, w j y = 1) (a : Values n J) : ‖interp w a‖ ≤ ‖a‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => ?_
  exact convex_bound (fun j => w j y) (fun j => hw j y) (hs y) a ‖a‖
    (fun j _ => norm_le_pi_norm a j)

theorem interp_approx (x : J → (levels n).X) (w : J → C((levels n).X, ℝ))
    (hw : ∀ j y, 0 ≤ w j y) (hs : ∀ y, ∑ j, w j y = 1) (a : system n)
    (δ : ℝ) (hd : 0 ≤ δ) (h : ∀ j y, w j y ≠ 0 → ‖a (x j) - a y‖ ≤ δ) :
    ‖interp w (fun j => a (x j)) - a‖ ≤ δ := by
  refine (ContinuousMap.norm_le _ hd).mpr fun y => ?_
  have eq : (interp w (fun j => a (x j)) - a) y =
      ∑ j, (w j y : ℂ) • (a (x j) - a y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
      hs y, Complex.ofReal_one, one_smul]
    rfl
  rw [eq]
  exact convex_bound (fun j => w j y) (fun j => hw j y) (hs y)
    (fun j => a (x j) - a y) δ (fun j => h j y)


def piece (w : C((levels n).X, ℝ)) (m : Mat (levels n).R) : system n :=
  ⟨fun y => (Real.sqrt (w y) : ℂ) • m, by fun_prop⟩

theorem interp_fact (w : J → C((levels n).X, ℝ)) (hw : ∀ j y, 0 ≤ w j y)
    (a b : Values n J) :
    interp w (star a * b) = ∑ j, star (piece (w j) (a j)) * piece (w j) (b j) := by
  apply ContinuousMap.ext
  intro y
  change (∑ j, (w j y : ℂ) • (star (a j) * b j)) = evalAt y (∑ j, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (w j y : ℂ) • (star (a j) * b j) =
    star ((Real.sqrt (w j y) : ℂ) • a j) * ((Real.sqrt (w j y) : ℂ) • b j)
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw j y)]

attribute [local instance] ambientOrder ambientOrdered

variable [PartialOrder (Values n J)] [StarOrderedRing (Values n J)]

def up (w : J → C((levels n).X, ℝ)) (hw : ∀ j y, 0 ≤ w j y) :
    Values n J →CP Ambient := by
  apply cp_of_gram ((tower.limIota n).toLinearMap.comp (interp w))
  intro k u
  apply gram_pos _ _ (fun j (a : Values n J) => tower.limIota n (piece (w j) (a j)))
  intro i j l
  change tower.limIota n (interp w (star (u (l,i)) * u (l,j))) = _
  rw [interp_fact w hw, map_sum]
  simp only [map_mul, map_star]

theorem up_contract (w : J → C((levels n).X, ℝ)) (hw : ∀ j y, 0 ≤ w j y)
    (hs : ∀ y, ∑ j, w j y = 1) (a : Values n J) : ‖up w hw a‖ ≤ ‖a‖ := by
  change ‖tower.limIota n (interp w a)‖ ≤ ‖a‖
  rw [tower.norm_limIota]
  exact interp_contract w hw hs a

end XLIX
