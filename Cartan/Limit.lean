import Cartan.Definitions
import GroupApproximation.Analysis.LIXLimitSeparable
import Mathlib.Analysis.Normed.Operator.Extend
open Filter Topology GroupApproximation GroupApproximation.LIX
open scoped Matrix.Norms.L2Operator

/-! Linear extension and approximation in a sequential limit. -/
noncomputable section

namespace GroupApproximation.LIX.CStarTower

variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] (T : CStarTower A)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem limit_ind {P : T.Limit → Prop}
    (hc : IsClosed {x | P x}) (hs : ∀ n x, P (T.limIota n x)) (x : T.Limit) : P x := by
  refine (CStarCompletion.denseRange_coeStarAlgHom T.Colim).induction_on (p := P) x hc ?_
  intro z
  obtain ⟨n, a, rfl⟩ := T.exists_iota z
  exact hs n a

theorem limit_ind₂ {P : T.Limit → T.Limit → Prop}
    (hc : IsClosed {x : T.Limit × T.Limit | P x.1 x.2})
    (hs : ∀ n x y, P (T.limIota n x) (T.limIota n y)) :
    ∀ x y, P x y := by
  refine (CStarCompletion.denseRange_coeStarAlgHom T.Colim).induction_on₂ (p := P) hc ?_
  exact T.ind₂ (fun n a b => hs n a b)

theorem approx (x : T.Limit) {r : ℝ} (hr : 0 < r) :
    ∃ n, ∃ a : A n, ‖T.limIota n a - x‖ < r := by
  obtain ⟨y, hy, hmem⟩ := Metric.dense_iff.mp T.dense_iUnion_stage x r hr
  obtain ⟨n, a, rfl⟩ := Set.mem_iUnion.mp hmem
  exact ⟨n, a, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩

theorem approx_finite (F : Finset T.Limit) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ F, ∃ a : A n, ‖T.limIota n a - x‖ < r := by
  choose i a ha using fun x : T.Limit => T.approx x hr
  refine ⟨F.sup i, fun n hn x hx => ?_⟩
  have h : i x ≤ n := (Finset.le_sup (f := i) hx).trans hn
  exact ⟨T.climb n (i x) (a x), by rw [T.limIota_climb h]; exact ha x⟩

/-- Glue compatible contractive linear maps on the stages. -/
theorem extend_linear (f : ∀ n, A n →ₗ[ℂ] V)
    (hn : ∀ n a, ‖f n a‖ ≤ ‖a‖)
    (hs : ∀ n a, f (n+1) (T.succHom n a) = f n a) :
    ∃ g : T.Limit →L[ℂ] V, (∀ a, ‖g a‖ ≤ ‖a‖) ∧
      ∀ n a, g (T.limIota n a) = f n a := by
  have hc : ∀ i j, i ≤ j → ∀ a, f j (T.climb j i a) = f i a := by
    intro i j h a
    induction j, h using Nat.le_induction with
    | base => rw [T.climb_self]
    | succ j h ih => rw [T.climb_succ h, hs, ih]
  let raw : T.Colim → V := Quotient.lift (fun x : Σ n, A n => f x.1 x.2) (by
    intro x y he
    obtain ⟨j, hx, hy, hxy⟩ := he
    exact (hc _ j hx _).symm.trans ((congrArg (f j) hxy).trans (hc _ j hy _)))
  have he (n : ℕ) (x : A n) : raw (T.mkAt n x) = f n x := rfl
  let L : T.Colim →ₗ[ℂ] V :=
    { toFun := raw
      map_add' := T.ind₂ (by intro n x y; rw [T.mkAt_add, he, he, he, map_add])
      map_smul' := fun c => T.ind (by intro n x; rw [T.mkAt_smul, he, he, map_smul]; rfl) }
  let e : T.Colim →ₗ[ℂ] T.Limit := (CStarCompletion.coeStarAlgHom T.Colim).toLinearMap
  have hd : DenseRange e := CStarCompletion.denseRange_coeStarAlgHom T.Colim
  have hnorm : ∀ x, ‖L x‖ ≤ 1 * ‖e x‖ := by
    intro x
    obtain ⟨i, a, rfl⟩ := T.exists_iota x
    change ‖f i a‖ ≤ 1 * ‖T.limIota i a‖
    rw [one_mul, T.norm_limIota]
    exact hn i a
  refine ⟨L.extendOfNorm e, fun x => ?_, fun i a => ?_⟩
  · simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le hd 1 hnorm x
  · exact LinearMap.extendOfNorm_eq hd ⟨1, hnorm⟩ (T.iota i a)

end GroupApproximation.LIX.CStarTower
