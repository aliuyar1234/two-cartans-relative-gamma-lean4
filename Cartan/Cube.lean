import Cartan.Definitions
import FixedPointTheorems.brouwer

/-! A quantitative obstruction for block scalar diagonals over cubes. -/
noncomputable section
namespace XLIX

abbrev Cube (I : Type) := Set.Icc (fun _ : I => (-1 : ℝ)) (fun _ => 1)
variable {I : Type} [Fintype I]

instance cube_inhabited : Inhabited (Cube I) :=
  ⟨⟨fun _ => 0, fun _ => by norm_num, fun _ => by norm_num⟩⟩

def coord (x : Cube I) (i : I) : ℂ := (x.val i : ℂ)

omit [Fintype I] in
theorem coord_bound (x : Cube I) (i : I) : ‖coord x i‖ ≤ 1 := by
  rw [coord, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨x.property.1 i, x.property.2 i⟩

theorem cube_match (f : Cube I → I → ℂ) (hc : ∀ i, Continuous fun x => f x i)
    (hr : ∀ x i, star (f x i) = f x i) (hn : ∀ x i, ‖f x i‖ ≤ 1) :
    ∃ x : Cube I, ∀ i, f x i = coord x i := by
  let g (x : Cube I) : I → ℝ := fun i => (f x i).re
  have hg (x : Cube I) (i : I) : |g x i| ≤ 1 := (Complex.abs_re_le_norm _).trans (hn x i)
  let F : C(Cube I, Cube I) :=
    ⟨fun x => ⟨g x, fun i => (abs_le.mp (hg x i)).1, fun i => (abs_le.mp (hg x i)).2⟩,
      (continuous_pi fun i => (hc i).re).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point (Cube I) (convex_Icc _ _) isCompact_Icc
    (Set.nonempty_coe_sort.mp inferInstance) F
  refine ⟨x, fun i => ?_⟩
  apply Complex.ext
  · exact congrArg (fun y : Cube I => y.val i) hx
  · have him := congrArg Complex.im (hr x i)
    simp only [Complex.star_def, Complex.conj_im] at him
    rw [coord, Complex.ofReal_im]
    linarith

def defect (b : Cube I → I → ℂ) (δ : ℝ) : Prop :=
  ∀ x, ∑ i, ‖b x i - coord x i‖ ≤ (Fintype.card I : ℝ) * δ

theorem cube_obstruction {b : Cube I → I → ℂ} {δ : ℝ} (hb : defect b δ)
    (f : Cube I → I → ℂ) (hc : ∀ i, Continuous fun x => f x i)
    (hr : ∀ x i, star (f x i) = f x i) (hn : ∀ x i, ‖f x i‖ ≤ 1) :
    ∃ x, ‖∑ i, (f x i * f x i - b x i * f x i)‖ ≤ (Fintype.card I : ℝ) * δ := by
  obtain ⟨x, hx⟩ := cube_match f hc hr hn
  refine ⟨x, (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hb x))⟩
  intro i _
  rw [← sub_mul, norm_mul]
  have h := mul_le_of_le_one_right (norm_nonneg (f x i - b x i)) (hn x i)
  rw [norm_sub_rev (f x i), hx i] at h ⊢
  exact h

end XLIX
