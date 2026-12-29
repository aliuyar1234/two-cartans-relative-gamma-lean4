import Cartan.Chain

noncomputable section
open GroupApproximation GroupApproximation.LIX Filter Topology
namespace XLIX

section Clip
variable {R : Type} [CStarAlgebra R]

def clip (a : R) : R :=
  (((2 : ℝ) * max 1 ‖a‖)⁻¹ : ℝ) • (a + star a)

theorem clip_sa (a : R) : IsSelfAdjoint (clip a) := by
  simp only [IsSelfAdjoint, clip, star_smul, star_trivial, star_add, star_star, add_comm]

theorem clip_bound (a : R) : ‖clip a‖ ≤ 1 := by
  unfold clip
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he := norm_add_le a (star a)
  rw [norm_star] at he
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [le_max_right (1 : ℝ) ‖a‖]

theorem clip_fixed (a : R) (ha : IsSelfAdjoint a) (hn : ‖a‖ ≤ 1) : clip a = a := by
  rw [clip, max_eq_left hn, ha.star_eq, mul_one, ← two_smul ℝ a, inv_smul_smul₀ (by norm_num)]

theorem clip_mem {D : StarSubalgebra ℂ R} {a : R} (ha : a ∈ D) : clip a ∈ D := by
  unfold clip
  rw [← Complex.coe_smul]
  have hs : star a ∈ D := star_mem ha
  exact D.smul_mem (D.add_mem ha hs) _

theorem clip_continuous : Continuous (clip : R → R) := by
  unfold clip
  have h₁ : Continuous (fun _ : R => (1 : ℝ)) := continuous_const
  have h₂ : Continuous (fun _ : R => (2 : ℝ)) := continuous_const
  have hc := (h₂.mul (h₁.max (continuous_norm (E := R)))).inv₀ (by intro x; dsimp; positivity)
  exact hc.smul (continuous_id.add continuous_star)

end Clip

namespace Chain
variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] {T : CStarTower A} (C : Chain T)

/-- A finite-stage inequality survives completion when it holds at
every subsequent stage. The detecting trace may vary with the stage. -/
theorem obstruction (b : ∀ i, A i) (hb : ∀ i, b i ∈ C.D i)
    (hstep : ∀ i, T.succHom i (b i) = b (i+1))
    (hbad : ∀ i (v : A i), v ∈ C.D i → IsSelfAdjoint v → ‖v‖ ≤ 1 →
      ∃ τ : A i →ₗ[ℂ] ℂ, Tracial τ ∧ ‖τ (v * v - b i * v)‖ ≤ 1 / 4) :
    Obstructs C.alg (T.limIota 0 (b 0)) := by
  let c := T.limIota 0 (b 0)
  have he (n : ℕ) : T.limIota n (b n) = c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hstep n, T.limIota_succHom, ih]
  have hstage (i : ℕ) (x : A i) (hx : x ∈ C.D i)
      (hs : IsSelfAdjoint x) (hn : ‖x‖ ≤ 1) :
      ∃ τ : T.Limit →ₗ[ℂ] ℂ, Tracial τ ∧
        ‖τ (T.limIota i x * T.limIota i x - c * T.limIota i x)‖ ≤ 1 / 4 := by
    have hc (j : ℕ) : T.climb j i x ∈ C.D j ∧ IsSelfAdjoint (T.climb j i x) ∧
        ‖T.climb j i x‖ ≤ 1 := by
      by_cases hj : i ≤ j
      · exact ⟨C.climb_mem hj hx, hs.map (T.climbHom hj), (T.climb_norm hj x).trans_le hn⟩
      · have hz : T.climb j i x = 0 := by
          induction j with
          | zero => rw [T.climb_zero_eq, dite_eq_right (by omega)]
          | succ j ih => rw [T.climb_succ_eq, dite_eq_right (by omega), ih (by omega), map_zero]
        rw [hz]
        exact ⟨(C.D j).zero_mem, IsSelfAdjoint.zero _, by simp⟩
    choose f hf hnorm using fun j => hbad j _ (hc j).1 (hc j).2.1 (hc j).2.2
    obtain ⟨τ, hτ, ht⟩ := limit_trace T f hf
    refine ⟨τ, hτ, ?_⟩
    rw [← he i, ← map_mul, ← map_mul, ← map_sub]
    apply le_of_tendsto (ht i (x * x - b i * x)).norm
    filter_upwards [onTail i] with j hj
    have hbj : T.climb j i (b i) = b j := T.limIota_injective j (by
      rw [T.limIota_climb hj, he, he])
    simp only [sub_eq_add_neg, T.climb_add hj, T.climb_neg hj, T.climb_mul hj, hbj]
    simpa only [sub_eq_add_neg] using hnorm j
  refine ⟨C.mem (hb 0), ?_⟩
  intro v hv hsa hn η hη
  let G (a : T.Limit) := clip a * clip a - c * clip a
  have hg : Continuous G := by
    unfold G
    exact (clip_continuous.mul clip_continuous).sub (continuous_const.mul clip_continuous)
  have hv' : v ∈ closure (⋃ i, (C.image i : Set T.Limit)) := by rw [← C.carrier]; exact hv
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (image_closure_subset_closure_image hg (Set.mem_image_of_mem G hv')) η hη
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨a, ha, rfl⟩ := StarSubalgebra.mem_map.mp hi
  obtain ⟨τ, hτ, hbound⟩ := hstage i _ (clip_mem ha) (clip_sa _) (clip_bound _)
  have hclip : T.limIota i (clip a) = clip (T.limIota i a) := by
    simp only [clip, T.norm_limIota, ← Complex.coe_smul, map_smul, map_add, map_star]
  rw [hclip] at hbound
  refine ⟨τ, hτ, ?_⟩
  have heq : G v = v * v - c * v := by simp only [G, clip_fixed v hsa hn]
  rw [← heq, ← sub_add_cancel (G v) (G (T.limIota i a)), map_add]
  apply (norm_add_le _ _).trans
  rw [add_comm (1 / 4 : ℝ)]
  exact add_le_add ((hτ.2.1 _).trans (by rw [← dist_eq_norm]; exact hd.le)) hbound

end Chain
end XLIX
