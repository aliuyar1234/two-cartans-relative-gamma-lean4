import Cartan.Chain

noncomputable section
open GroupApproximation GroupApproximation.LIX Filter Topology
namespace XLIX.Chain
variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] {T : CStarTower A}
variable (C : Chain T)

/-- A finite-stage expectation and normalizers that survive later maps.
The last condition tests maximal abelianness using all later diagonals. -/
structure Data (C : Chain T) where
  E : ∀ i, A i →ₗ[ℂ] A i
  contract : ∀ i x, ‖E i x‖ ≤ ‖x‖
  into : ∀ i x, E i x ∈ C.D i
  fixed : ∀ i x, x ∈ C.D i → E i x = x
  compatible : ∀ i x, E (i+1) (T.succHom i x) = T.succHom i (E i x)
  tr : ∀ i, A i →ₗ[ℂ] ℂ
  trace : ∀ i, Tracial (tr i)
  preserves : ∀ i x, tr i (E i x) = tr i x
  abelian : ∀ i, ∀ a ∈ C.D i, ∀ b ∈ C.D i, a * b = b * a
  M : ∀ i, Set (A i)
  pushM : ∀ i a, a ∈ M i → T.succHom i a ∈ M (i+1)
  normal : ∀ i a, a ∈ M i → Normalizes (C.D i) a
  span : ∀ i (a : A i), a ∈ Submodule.span ℂ (M i)
  detect : ∀ i (a : A i) (δ : ℝ), 0 ≤ δ →
    (∀ j ≥ i, ∀ u ∈ C.D j, ‖u‖ ≤ 1 → ‖T.climb j i a * u - u * T.climb j i a‖ ≤ δ) →
    ‖a - E i a‖ ≤ δ

namespace Data
variable {C} (d : Data C)

theorem climb_E {i j : ℕ} (h : i ≤ j) (a : A i) :
    d.E j (T.climb j i a) = T.climb j i (d.E i a) := by
  induction j, h using Nat.le_induction with
  | base => simp only [T.climb_self]
  | succ j h ih => rw [T.climb_succ h, T.climb_succ h, d.compatible, ih]

include d

theorem maximal (x : T.Limit) (hx : ∀ u ∈ C.alg, x * u = u * x) : x ∈ C.alg := by
  suffices x ∈ closure (C.alg : Set T.Limit) by rwa [C.closed.closure_eq] at this
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨i, a, ha⟩ := T.approx x (show (0 : ℝ) < ε / 4 by positivity)
  have he : ‖a - d.E i a‖ ≤ ε / 2 := by
    refine d.detect i a (ε / 2) (by positivity) ?_
    intro j h u hu hn
    rw [← T.norm_limIota j, map_sub, map_mul, map_mul, T.limIota_climb h]
    let y := T.limIota i a - x
    let v := T.limIota j u
    have hv : ‖v‖ ≤ 1 := by simpa only [v, T.norm_limIota] using hn
    have heq : T.limIota i a * v - v * T.limIota i a = y * v - v * y := by
      dsimp only [y, v]
      rw [sub_mul, mul_sub, hx _ (C.mem hu)]
      abel
    rw [heq]
    apply (norm_sub_le _ _).trans
    have h₁ := (norm_mul_le y v).trans (mul_le_of_le_one_right (norm_nonneg y) hv)
    have h₂ := (norm_mul_le v y).trans (mul_le_of_le_one_left (norm_nonneg y) hv)
    change ‖y‖ < ε / 4 at ha
    linarith
  refine ⟨T.limIota i (d.E i a), C.mem (d.into i a), ?_⟩
  apply lt_of_le_of_lt (dist_triangle x (T.limIota i a) _)
  rw [dist_comm x, dist_eq_norm, dist_eq_norm, ← map_sub, T.norm_limIota]
  linarith

theorem expectation_stage (hs : IsSimpleCStar T.Limit) :
    ∃ E : T.Limit →ₗ[ℂ] T.Limit, (∀ a, ‖E a‖ ≤ ‖a‖) ∧ (∀ a, E a ∈ C.alg) ∧
      (∀ a ∈ C.alg, E a = a) ∧ (∀ a, E (star a * a) = 0 → a = 0) ∧
      (∀ i a, E (T.limIota i a) = T.limIota i (d.E i a)) := by
  let f (i : ℕ) := (T.limIota i).toLinearMap.comp (d.E i)
  have hf (i : ℕ) (a : A i) : ‖f i a‖ ≤ ‖a‖ := by
    change ‖T.limIota i (d.E i a)‖ ≤ ‖a‖
    rw [T.norm_limIota]
    exact d.contract i a
  have hc (i : ℕ) (a : A i) : f (i+1) (T.succHom i a) = f i a := by
    change T.limIota (i+1) (d.E (i+1) (T.succHom i a)) = T.limIota i (d.E i a)
    rw [d.compatible, T.limIota_succHom]
  obtain ⟨E, hn, hE⟩ := T.extend_linear f hf hc
  change ∀ i a, E (T.limIota i a) = T.limIota i (d.E i a) at hE
  refine ⟨E.toLinearMap, hn, ?_, ?_, ?_, hE⟩
  · exact T.limit_ind (P := fun a => E a ∈ C.alg) (C.closed.preimage E.continuous)
      fun i a => by rw [hE]; exact C.mem (d.into i a)
  · intro a ha
    refine C.ind (P := fun y => E y = y) (isClosed_eq E.continuous continuous_id) 0 ?_ ha
    intro i _ y hy
    rw [hE, d.fixed _ _ hy]
  · obtain ⟨τ, hτ, ht⟩ := limit_trace T d.tr d.trace
    let L := τ.mkContinuous 1 (by simpa only [one_mul] using hτ.2.1)
    have hpres : ∀ y, L (E y) = L y := by
      refine T.limit_ind (P := fun y => L (E y) = L y)
        (isClosed_eq (L.continuous.comp E.continuous) L.continuous) ?_
      intro i a
      rw [hE]
      apply tendsto_nhds_unique (ht i (d.E i a))
      refine (ht i a).congr' ?_
      filter_upwards [onTail i] with j hj
      rw [← d.climb_E hj, d.preserves]
    intro a ha
    let := CStarAlgebra.spectralOrder T.Limit
    have := CStarAlgebra.spectralOrderedRing T.Limit
    refine hτ.faithful hs a ?_
    change E (star a * a) = 0 at ha
    change L (star a * a) = 0
    rw [← hpres, ha, map_zero]

theorem cartan (hs : IsSimpleCStar T.Limit) : Cartan C.alg := by
  obtain ⟨E,hn,hi,hf,hfaith,_⟩ := d.expectation_stage hs
  exact ⟨C.closed, fun x => ⟨fun hx => C.comm d.abelian hx, d.maximal x⟩,
    C.regular d.M d.pushM d.normal d.span, E,hn,hi,hf,hfaith⟩

end Data
end XLIX.Chain
