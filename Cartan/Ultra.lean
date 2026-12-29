import Cartan.LimitTest

/-! Relative uniform Γ written in representatives. All equalities in the
uniform tracial ultrapower are expanded using its defining ideal. -/

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra
open scoped ComplexOrder
variable {A : Type} [CStarAlgebra A]

/-- Membership of a bounded sequence in the uniform trace kernel. -/
def Null₂ (U : Filter ℕ) (x : ℕ → A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ τ : A →ₗ[ℂ] ℂ, Tracial τ →
    ‖τ (star (x n) * x n)‖ < ε

/-- The projections are represented by arbitrary bounded sequences.
Splitting is tested against every sequence of tracial states. -/
def RelativeGamma (U : Filter ℕ) (D : StarSubalgebra ℂ A) (S : Set A) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ p : ℕ → Fin k → A,
    (∀ n i, p n i ∈ D) ∧ (∃ C : ℝ, ∀ n i, ‖p n i‖ ≤ C) ∧
    Null₂ U (fun n => (∑ i, p n i) - 1) ∧
    ∀ i, Null₂ U (fun n => star (p n i) - p n i) ∧
      Null₂ U (fun n => p n i * p n i - p n i) ∧
      (∀ a : A, Null₂ U (fun n => p n i * a - a * p n i)) ∧
      ∀ a ∈ S, ∀ τ : ℕ → A →ₗ[ℂ] ℂ, (∀ n, Tracial (τ n)) →
        Tendsto (fun n => k • τ n (a * p n i) - τ n a) U (𝓝 0)

theorem null₂_zero (U : Filter ℕ) {x : ℕ → A} (h : ∀ n, x n = 0) : Null₂ U x := by
  intro ε hε
  exact Eventually.of_forall fun n τ _ => by rw [h, mul_zero, map_zero, norm_zero]; exact hε

theorem bad_no_half (U : Filter ℕ) [U.NeBot] (p : ℕ → Ambient)
    (hp : ∀ n, p n ∈ bad.alg) (hi : Null₂ U (fun n => p n * p n - p n)) :
    ¬ (∀ τ : ℕ → Ambient →ₗ[ℂ] ℂ, (∀ n, Tracial (τ n)) →
      Tendsto (fun n => 2 • τ n (test * p n) - τ n test) U (𝓝 0)) := by
  intro h
  choose τ hτ he using fun n => test_limit (p n) (hp n)
  have ht := (Metric.tendsto_nhds.mp (h τ hτ) (1/8) (by norm_num)).and
    (hi (1/1024) (by norm_num))
  obtain ⟨n,hs,hh⟩ := ht.exists
  rw [dist_zero_right] at hs
  have hd : ‖τ n (squareError (p n))‖ < 1 / 1024 := hh _ (hτ n)
  have heq : τ n (gap test (p n)) + (2 • τ n (test * p n) - τ n test) = 1 := by
    simp only [gap, mul_sub, mul_add, mul_one, map_sub, map_add, (hτ n).1, two_smul]
    abel
  have hnorm := norm_add_le (τ n (gap test (p n))) (2 • τ n (test * p n) - τ n test)
  rw [heq, norm_one] at hnorm
  linarith [he n]

theorem bad_ultra (U : Filter ℕ) [U.NeBot] (S : Set Ambient) (hS : test ∈ S) :
    ¬ RelativeGamma U bad.alg S := by
  intro h
  obtain ⟨p,hp,_,_,hp'⟩ := h 2 (by decide)
  exact bad_no_half U (fun n => p n 0) (fun n => hp n 0) (hp' 0).2.1
    ((hp' 0).2.2.2 test hS)

end XLIX

