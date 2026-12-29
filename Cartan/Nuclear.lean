import Cartan.Interpolation

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra
attribute [local instance] ambientOrder ambientOrdered

/-- Uniformly approximate any specified finite family in a single stage. -/
theorem partition {n : ℕ} (F : Finset (system n)) {δ : ℝ} (hd : 0 < δ) :
    ∃ (k : ℕ) (x : Fin k → (levels n).X) (w : Fin k → C((levels n).X, ℝ)),
      (∀ j y, 0 ≤ w j y) ∧ (∀ y, ∑ j, w j y = 1) ∧
      ∀ a ∈ F, ‖interp w (fun j => a (x j)) - a‖ ≤ δ := by
  let U (x : (levels n).X) := ⋂ f ∈ F, {y | ‖f x - f y‖ < δ}
  have ho : ∀ x, IsOpen (U x) := by
    intro x
    apply isOpen_biInter_finset
    intro f _
    exact isOpen_lt (continuous_const.sub f.continuous).norm continuous_const
  have hc : Set.univ ⊆ ⋃ x, U x := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, by simp [U, hd]⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let sample (j : Fin S.card) := (S.equivFin.symm j).val
  have hc' : Set.univ ⊆ ⋃ j, U (sample j) := by
    intro y hy
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hS hy)
    refine Set.mem_iUnion.mpr ⟨S.equivFin ⟨x,hx⟩, ?_⟩
    simpa only [sample, Equiv.symm_apply_apply] using h
  obtain ⟨w,hs,h1,hp,_⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun j => ho (sample j)) isCompact_univ hc'
  have hw : ∀ j y, 0 ≤ w j y := fun j y => (hp j y).1
  have he : ∀ y, ∑ j, w j y = 1 := fun y => by
    simpa only [Finset.sum_apply, Pi.one_apply] using h1 (Set.mem_univ y)
  refine ⟨S.card,sample,w,hw,he,fun a ha => interp_approx sample w hw he a δ hd.le ?_⟩
  intro j y hy
  have hm : y ∈ U (sample j) := hs j (subset_closure (show y ∈ Function.support (w j) from hy))
  exact le_of_lt (Set.mem_iInter.mp (Set.mem_iInter.mp hm a) ha)

/-- Contractivity allows the finite approximation to be taken in any
sufficiently late stage. -/
theorem through_finite {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (u : Ambient →CP B) (v : B →CP Ambient) (hu : ∀ a, ‖u a‖ ≤ ‖a‖)
    (hv : ∀ b, ‖v b‖ ≤ ‖b‖) (x y : Ambient) :
    ‖v (u x) - x‖ ≤ 2 * ‖y - x‖ + ‖v (u y) - y‖ := by
  have h : ‖v (u x) - v (u y)‖ ≤ ‖y - x‖ := by
    rw [← map_sub, ← map_sub, norm_sub_rev y]
    exact (hv _).trans (hu _)
  have h₁ := dist_triangle (v (u x)) (v (u y)) x
  have h₂ := dist_triangle (v (u y)) y x
  simp only [dist_eq_norm] at h₁ h₂
  linarith

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
theorem ambient_nuclear : Nuclear Ambient := by
  intro F ε hε
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨n,hn⟩ := tower.approx_finite F hd
  choose a ha using fun t : F => hn n le_rfl t.val t.property
  obtain ⟨k,x,w,hw,hs,h⟩ := partition (Finset.univ.image a) hd
  let := CStarAlgebra.spectralOrder (Values n (Fin k))
  have := CStarAlgebra.spectralOrderedRing (Values n (Fin k))
  refine ⟨Values n (Fin k), inferInstance, inferInstance, inferInstance, inferInstance,
    down x, up w hw, takeSamples_norm x, up_contract w hw hs, ?_⟩
  intro b hb
  let t : F := ⟨b,hb⟩
  apply lt_of_le_of_lt (through_finite (down x) (up w hw) (takeSamples_norm x)
    (up_contract w hw hs) b (tower.limIota n (a t)))
  have he : ‖up w hw (down x (tower.limIota n (a t))) - tower.limIota n (a t)‖ ≤ ε / 4 := by
    change ‖tower.limIota n (interp w (takeSamples x (tower.limIota n (a t)))) -
      tower.limIota n (a t)‖ ≤ ε / 4
    rw [takeSamples_at, ← map_sub, tower.norm_limIota]
    exact h (a t) (Finset.mem_image_of_mem a (Finset.mem_univ t))
  have ht : ‖tower.limIota n (a t) - b‖ < ε / 4 := ha t
  linarith

end XLIX
