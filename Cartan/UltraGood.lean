import Cartan.Ultra
import Cartan.Nuclear

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

theorem lift_split {k n : ℕ} (h : Split (tower.succHom n) (good.D (n+1)) k) :
    Split (tower.limIota n) good.alg k := by
  obtain ⟨p,hs,hp⟩ := h
  let φ := tower.limIota (n+1)
  refine ⟨fun i => φ (p i), by rw [← map_sum, hs, map_one], fun i => ?_⟩
  obtain ⟨hd,hsa,hb,hn,hi,hc,ht⟩ := hp i
  refine ⟨good.mem hd, hsa.map φ, ?_, (NonUnitalStarAlgHom.norm_apply_le φ _).trans hn, ?_, ?_, ?_⟩
  · rw [← map_add, ← map_one φ, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans hb
  · rw [← map_mul, hi]
  · intro a
    have he : tower.limIota n a = φ (tower.succHom n a) := (tower.limIota_succHom n a).symm
    rw [he, ← map_mul, ← map_mul, hc]
  · intro τ hτ a
    have he : tower.limIota n a = φ (tower.succHom n a) := (tower.limIota_succHom n a).symm
    rw [he, ← map_mul]
    exact ht _ (hτ.pull φ) a

theorem repeated_split {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ n ≥ N, Split (tower.limIota n) good.alg k := by
  obtain ⟨n,hn,he⟩ := copies_often hk N
  refine ⟨n,hn,lift_split ?_⟩
  rw [← he]
  exact (link n).divides

theorem good_ultra (U : Filter ℕ) (hu : U ≤ atTop) (S : Set Ambient) :
    RelativeGamma U good.alg S := by
  intro k hk
  choose m hm h using repeated_split hk
  unfold Split at h
  choose p hsum hp using h
  have estimates (i : Fin k) (a : Ambient) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in U, ∀ τ : Ambient →ₗ[ℂ] ℂ, Tracial τ →
        ‖τ (star (p n i*a-a*p n i) * (p n i*a-a*p n i))‖ < ε ∧
        ‖k • τ (a*p n i) - τ a‖ < ε := by
    obtain ⟨N,hN⟩ := tower.approx_finite {a}
      (show (0:ℝ) < min (1/4) (ε / (k+4)) by positivity)
    filter_upwards [(eventually_ge_atTop N).filter_mono hu] with n hn
    intro τ hτ
    obtain ⟨x,hx⟩ := hN (m n) (hn.trans (hm n)) a (Finset.mem_singleton_self _)
    obtain ⟨_,_,_,hb,_,hc,ht⟩ := hp n i
    exact split_estimates k hτ hb (hc x) (ht τ hτ x) hx
  refine ⟨p,fun n i => (hp n i).1,⟨1,fun n i => (hp n i).2.2.2.1⟩,
    null₂_zero U (fun n => sub_eq_zero.mpr (hsum n)),fun i => ?_⟩
  refine ⟨null₂_zero U (fun n => sub_eq_zero.mpr (hp n i).2.1.star_eq),
    null₂_zero U (fun n => sub_eq_zero.mpr (hp n i).2.2.2.2.1), ?_, ?_⟩
  · intro a ε hε
    filter_upwards [estimates i a ε hε] with n hn
    exact fun τ hτ => (hn τ hτ).1
  · intro a _ τ hτ
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [estimates i a ε hε] with n hn
    rw [dist_zero_right]
    exact (hn _ (hτ n)).2

theorem distinct : good.alg ≠ bad.alg := by
  intro h
  have hg := good_ultra atTop le_rfl (bad.alg : Set Ambient)
  rw [h] at hg
  exact bad_ultra atTop _ test_mem hg

theorem ambient_trace : ∃ τ : Ambient →ₗ[ℂ] ℂ, Tracial τ := by
  obtain ⟨τ,hτ,_⟩ := test_limit 0 bad.alg.zero_mem
  exact ⟨τ,hτ⟩

end XLIX

