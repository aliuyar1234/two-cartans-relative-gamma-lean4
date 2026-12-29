import Cartan.StageTest

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

def test : Ambient := tower.limIota 0 (levels 0).b

theorem test_mem : test ∈ bad.alg := bad.mem (levels 0).hb.diagonal

theorem test_eq (n : ℕ) : tower.limIota n (levels n).b = test := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tower.succHom n (levels n).b = (levels (n+1)).b := (link n).test
    rw [← h, tower.limIota_succHom, ih]

theorem test_stage (i : ℕ) (p : system i) (hp : p ∈ bad.D i) :
    ∃ τ : Ambient →ₗ[ℂ] ℂ, Tracial τ ∧
      ‖τ (gap test (tower.limIota i p))‖ ≤ 1/2 + 64 * ‖τ (squareError (tower.limIota i p))‖ := by
  let q (j : ℕ) := if i ≤ j then tower.climb j i p else 0
  have hq (j : ℕ) : q j ∈ bad.D j := by
    unfold q
    split
    · exact bad.climb_mem (by assumption) hp
    · exact (bad.D j).zero_mem
  choose f hf hnorm using fun j => (levels j).hb.test_arbitrary (q j) (hq j)
  obtain ⟨τ,hτ,ht⟩ := limit_trace tower f hf
  refine ⟨τ,hτ,?_⟩
  rw [← test_eq i, ← gap_map, ← squareError_map]
  apply le_of_tendsto_of_tendsto (ht i (gap (levels i).b p)).norm
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (ht i (squareError p)).norm))
  filter_upwards [onTail i] with j hj
  have hbj : tower.climb j i (levels i).b = (levels j).b := tower.limIota_injective j (by
    rw [tower.limIota_climb hj, test_eq, test_eq])
  change ‖f j (tower.climbHom hj (gap (levels i).b p))‖ ≤
    1/2 + 64 * ‖f j (tower.climbHom hj (squareError p))‖
  rw [gap_map, squareError_map, CStarTower.climbHom_apply, CStarTower.climbHom_apply, hbj]
  simpa only [q, ite_eq_left hj] using hnorm j

theorem test_limit (p : Ambient) (hp : p ∈ bad.alg) :
    ∃ τ : Ambient →ₗ[ℂ] ℂ, Tracial τ ∧
      ‖τ (gap test p)‖ ≤ 3/4 + 64 * ‖τ (squareError p)‖ := by
  let G (a : Ambient) := (gap test a, squareError a)
  have hg : Continuous G := by unfold G gap squareError; fun_prop
  have hp' : p ∈ closure (⋃ i, (bad.image i : Set Ambient)) := by rw [← bad.carrier]; exact hp
  obtain ⟨_, ⟨z,hz,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp
    (image_closure_subset_closure_image hg (Set.mem_image_of_mem G hp')) (1/512) (by norm_num)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := StarSubalgebra.mem_map.mp hi
  obtain ⟨τ,hτ,h⟩ := test_stage i a ha
  refine ⟨τ,hτ,?_⟩
  let z := tower.limIota i a
  change dist (gap test p, squareError p) (gap test z, squareError z) < _ at hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hc (x y : Ambient) (hxy : dist x y < 1 / 512) : ‖τ x‖ < 1/512 + ‖τ y‖ := by
    rw [dist_eq_norm] at hxy
    have hu := (hτ.2.1 _).trans_lt hxy
    rw [map_sub] at hu
    exact (norm_le_norm_sub_add (τ x) (τ y)).trans_lt (by linarith)
  have hl := hc (gap test p) (gap test z) hd.1
  have hr := hc (squareError z) (squareError p) (by rw [dist_comm]; exact hd.2)
  change ‖τ (gap test z)‖ ≤ 1/2 + 64 * ‖τ (squareError z)‖ at h
  linarith

end XLIX
