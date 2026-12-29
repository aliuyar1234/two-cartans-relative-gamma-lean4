import Cartan.BuildLevels

noncomputable section
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator
namespace XLIX

theorem path {i j : ℕ} (h : i ≤ j) :
    ∃ P : (levels j).X → (levels i).X, Function.Surjective P ∧
      (∀ y w, dist (P y) (P w) ≤ dist y w) ∧
      (∀ (a : system i) y, ‖a (P y)‖ ≤ ‖tower.climb j i a y‖) := by
  induction j, h using Nat.le_induction with
  | base =>
    exact ⟨id, Function.surjective_id, fun _ _ => le_rfl, fun a y => by
      rw [tower.climb_self]; exact le_rfl⟩
  | succ j h ih =>
    obtain ⟨P,ho,hm,hc⟩ := ih
    refine ⟨P ∘ (link j).proj, ho.comp (link j).onto,
      fun y w => (hm _ _).trans ((link j).metric y w), ?_⟩
    intro a y
    rw [tower.climb_succ h]
    apply (hc a ((link j).proj y)).trans
    rw [← (link j).recover]
    exact sub_bound _ _

/-- Point evaluations can come arbitrarily close to the norm of any
fixed earlier section. The estimate uses contractivity of all the slices. -/
theorem point_test (i : ℕ) (f : system i) (x : (levels i).X) (ε : ℝ) (hε : 0 < ε) :
    ∃ j ≥ i, ∃ z : (levels j).X,
      ‖f x‖ < ‖tower.climb j i f z‖ + ε ∧
      (∀ a : system j, a z ≠ 0 → IsFull ((link j).φ a)) ∧
      (∀ a : system j, ‖a z - pin (a z)‖ ≤ ‖off ((link j).φ a default)‖) := by
  obtain ⟨r, hr, hδ⟩ := Metric.continuousAt_iff.mp
    (f.continuous.norm.continuousAt (x := x)) ε hε
  obtain ⟨j,hj,hsmall⟩ := ((eventually_ge_atTop i).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr))).exists
  obtain ⟨P,ho,hm,hc⟩ := path hj
  obtain ⟨y,rfl⟩ := ho x
  obtain ⟨z,hz,hfull,hpin⟩ := (link j).points y
  refine ⟨j,hj,z,?_,hfull,hpin⟩
  have hd : dist (P z) (P y) < r := (hm z y).trans_lt (by rw [dist_comm]; exact hz.trans hsmall)
  have he := hδ hd
  rw [Real.dist_eq] at he
  linarith [(abs_lt.mp he).1, hc f z]

theorem ambient_simple : IsSimpleCStar Ambient := by
  let := CStarAlgebra.spectralOrder Ambient
  have := CStarAlgebra.spectralOrderedRing Ambient
  apply tower.isSimpleCStar_limit_of_ne_zero
  intro i f hf
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (ContinuousMap.ext h)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨j,hj,z,hn,hfull,_⟩ := point_test i f x (‖f x‖ / 2) (by
    have := norm_pos_iff.mpr hx
    positivity)
  refine ⟨j+1, by omega, ?_⟩
  rw [tower.climb_succ hj]
  apply hfull
  exact norm_pos_iff.mp (by linarith [norm_pos_iff.mpr hx])

end XLIX

namespace XLIX
variable {i j : ℕ}

theorem climb_bad (h : i ≤ j) (a : system i) :
    (levels j).eb (tower.climb j i a) = tower.climb j i ((levels i).eb a) := by
  induction j, h using Nat.le_induction with
  | base => simp only [tower.climb_self]
  | succ j h ih =>
    rw [tower.climb_succ h, tower.climb_succ h, ← ih]
    exact (link j).compb _

theorem bad_detect (i : ℕ) (a : system i) (δ : ℝ)
    (h : ∀ j ≥ i, ∀ u ∈ bad.D j, ‖u‖ ≤ 1 →
      ‖tower.climb j i a * u - u * tower.climb j i a‖ ≤ δ) :
    ‖a - (levels i).eb a‖ ≤ δ := by
  by_contra! hne
  let f := a - (levels i).eb a
  have hex : ∃ x, δ < ‖f x‖ := by
    by_contra! hle
    exact hne.not_ge ((f.norm_le ((norm_nonneg _).trans (hle default))).mpr hle)
  obtain ⟨x,hx⟩ := hex
  obtain ⟨j,hj,z,hn,_,hp⟩ := point_test i f x (‖f x‖ - δ) (sub_pos.mpr hx)
  let g := tower.climb j i a
  have he : tower.climb j i f z = g z - pin (g z) := by
    unfold f
    change tower.climbHom hj (a - (levels i).eb a) z = _
    rw [map_sub, CStarTower.climbHom_apply, CStarTower.climbHom_apply, ← climb_bad hj]
    change g z - (levels j).eb g z = _
    rw [Level.eb, expect_std]
  have ho : ‖off (tower.climb (j+1) i a default)‖ ≤ δ := by
    have hu := off_detect (std (levels (j+1)).I (levels (j+1)).H)
      (tower.climb (j+1) i a) δ (h _ (by omega)) default
    simpa only [std, Change.iso_apply, Change.refl_act] using hu
  rw [tower.climb_succ hj] at ho
  have hb : ‖tower.climb j i f z‖ ≤ δ := by rw [he]; exact (hp g).trans ho
  linarith

theorem good_detect (i : ℕ) (a : system i) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ j ≥ i, ∀ u ∈ good.D j, ‖u‖ ≤ 1 →
      ‖tower.climb j i a * u - u * tower.climb j i a‖ ≤ δ) :
    ‖a - (levels i).eg a‖ ≤ δ := by
  have hi := h i le_rfl
  rw [tower.climb_self] at hi
  apply (ContinuousMap.norm_le _ hd).mpr
  intro x
  let V := (levels i).basis
  have ho := off_detect V a δ hi x
  rw [off_pin] at ho
  rw [← V.norm_act]
  change ‖V.iso (a x - expectation V a x)‖ ≤ δ
  rw [map_sub, expectation_apply]
  exact ho

end XLIX

namespace XLIX

def bad_data : Chain.Data bad where
  E i := (levels i).eb
  contract _ := expectation_contract _
  into _ := expectation_into _
  fixed _ := expectation_fixed _
  compatible i := (link i).compb
  tr i := traceAt (default : (levels i).X)
  trace _ := traceAt_tracial _
  preserves _ := expectation_trace _ _
  abelian _ := diag_comm _
  M i := (levels i).mb
  pushM i := (link i).monb
  normal _ := monomial_normal _
  span _ := monomial_span _
  detect i a δ _ := bad_detect i a δ

def good_data : Chain.Data good where
  E i := (levels i).eg
  contract _ := expectation_contract _
  into _ := expectation_into _
  fixed _ := expectation_fixed _
  compatible i := (link i).compg
  tr i := traceAt (default : (levels i).X)
  trace _ := traceAt_tracial _
  preserves _ := expectation_trace _ _
  abelian _ := diag_comm _
  M i := (levels i).mg
  pushM i := (link i).mong
  normal _ := monomial_normal _
  span _ := monomial_span _
  detect := good_detect

theorem bad_cartan : Cartan bad.alg := bad_data.cartan ambient_simple
theorem good_cartan : Cartan good.alg := good_data.cartan ambient_simple

end XLIX
