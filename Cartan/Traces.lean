import Cartan.Limit
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import GroupApproximation.Analysis.CStarSimple

open Filter Topology GroupApproximation GroupApproximation.LIX
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section
namespace XLIX

def tailFilter : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
instance : NeBot tailFilter := by unfold tailFilter; infer_instance

theorem onTail (i : ℕ) : ∀ᶠ j in tailFilter, i ≤ j :=
  (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le atTop)

theorem scalar_limit (f : ℕ → ℂ) (C : ℝ) (hf : ∀ᶠ n in tailFilter, ‖f n‖ ≤ C) :
    ∃ z, ‖z‖ ≤ C ∧ Tendsto f tailFilter (𝓝 z) := by
  let U := (Ultrafilter.of (atTop : Filter ℕ)).map f
  have hm : Metric.closedBall (0 : ℂ) C ∈ U := by
    change ∀ᶠ n in tailFilter, f n ∈ Metric.closedBall (0 : ℂ) C
    simpa only [Metric.mem_closedBall, dist_zero_right] using hf
  obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' U hm
  exact ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, ht⟩

variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] (T : CStarTower A)

/-- A sequence of stage traces need not be compatible. Along an ultrafilter
their restrictions to every fixed stage are compatible in the limit. -/
theorem limit_trace (f : ∀ n, A n →ₗ[ℂ] ℂ) (hf : ∀ n, Tracial (f n)) :
    ∃ τ : T.Limit →ₗ[ℂ] ℂ, Tracial τ ∧
      ∀ i a, Tendsto (fun j => f j (T.climb j i a)) tailFilter (𝓝 (τ (T.limIota i a))) := by
  have he (i : ℕ) (a : A i) : ∃ z, ‖z‖ ≤ ‖a‖ ∧
      Tendsto (fun j => f j (T.climb j i a)) tailFilter (𝓝 z) := by
    apply scalar_limit
    filter_upwards [onTail i] with j hj
    exact ((hf j).2.1 _).trans_eq (T.climb_norm hj a)
  choose g hg ht using he
  let l (i : ℕ) : A i →ₗ[ℂ] ℂ :=
    { toFun := g i
      map_add' := by
        intro a b
        apply tendsto_nhds_unique (ht i (a + b))
        refine ((ht i a).add (ht i b)).congr' ?_
        filter_upwards [onTail i] with j hj
        simp only [T.climb_add hj, map_add]
      map_smul' := by
        intro c a
        change g i (c • a) = c • g i a
        apply tendsto_nhds_unique (ht i (c • a))
        refine ((ht i a).const_smul c).congr' ?_
        filter_upwards [onTail i] with j hj
        simp only [T.climb_smul hj, map_smul] }
  have hs (i : ℕ) (a : A i) : l (i+1) (T.succHom i a) = l i a := by
    apply tendsto_nhds_unique (ht (i+1) (T.succHom i a))
    refine (ht i a).congr' ?_
    filter_upwards [onTail (i+1)] with j hj
    rw [← T.climb_succ_self, T.climb_trans (Nat.le_succ i) hj]
  obtain ⟨τ, hnorm, hτ⟩ := T.extend_linear l hg hs
  have hlim (i : ℕ) (a : A i) :
      Tendsto (fun j => f j (T.climb j i a)) tailFilter (𝓝 (τ (T.limIota i a))) := by
    rw [hτ]
    exact ht i a
  refine ⟨τ.toLinearMap, ⟨?_, hnorm, ?_, ?_⟩, hlim⟩
  · have h := hlim 0 1
    rw [map_one] at h
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [onTail 0] with j hj
    rw [T.climb_one hj, (hf j).1]
  · change ∀ x y, τ (x * y) = τ (y * x)
    refine T.limit_ind₂ (P := fun x y => τ (x * y) = τ (y * x))
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro i a b
    rw [← map_mul, ← map_mul]
    apply tendsto_nhds_unique (hlim i (a * b))
    refine (hlim i (b * a)).congr' ?_
    filter_upwards [onTail i] with j hj
    simp only [T.climb_mul hj]
    exact (hf j).2.2.1 _ _
  · change ∀ x, 0 ≤ τ (star x * x)
    refine T.limit_ind (P := fun x => 0 ≤ τ (star x * x))
      (IsClosed.preimage (f := fun x => τ (star x * x)) (by fun_prop) isClosed_Ici) ?_
    intro i a
    rw [← map_star, ← map_mul]
    apply ge_of_tendsto (hlim i (star a * a))
    filter_upwards [onTail i] with j hj
    rw [T.climb_mul hj, T.climb_star hj]
    exact (hf j).2.2.2 _

end XLIX

namespace XLIX

theorem Tracial.faithful {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (hs : IsSimpleCStar R) {τ : R →ₗ[ℂ] ℂ} (ht : Tracial τ) (x : R)
    (hx : τ (star x * x) = 0) : x = 0 := by
  let L : R →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τ (by
    intro a ha
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact ht.2.2.2 b)
  let J : Ideal R :=
    { carrier := {a | ∀ b, τ (b * a) = 0}
      zero_mem' := by intro b; simp
      add_mem' := by
        intro a c ha hc b
        rw [mul_add, map_add, ha b, hc b, zero_add]
      smul_mem' := by
        intro c a ha b
        change τ (b * (c * a)) = 0
        rw [← mul_assoc, ha (b * c)] }
  have : J.IsTwoSided := by
    constructor
    intro a b ha c
    rw [← mul_assoc, ht.2.2.1, ← mul_assoc, ha (b * c)]
  have hclosed : IsClosed (J : Set R) := by
    let l := τ.mkContinuous 1 (by simpa only [one_mul] using ht.2.1)
    change IsClosed {a | ∀ b, l (b * a) = 0}
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun b => isClosed_eq (by fun_prop) continuous_const)
  have hmem : x ∈ J := by
    intro b
    have h := PositiveLinearMap.norm_map_star_mul_le L (star b) x
    have h0 : L (star x * x) = 0 := hx
    rw [h0, norm_zero, Real.sqrt_zero, mul_zero, star_star] at h
    exact norm_le_zero_iff.mp h
  by_contra hn
  have h1 := (Ideal.eq_top_iff_one J).mp (hs.eq_top_of_mem hclosed hmem hn)
  have he : τ (1 * 1) = 0 := h1 1
  rw [one_mul, ht.1] at he
  exact one_ne_zero he

end XLIX
