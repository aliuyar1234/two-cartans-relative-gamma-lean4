import Cartan

/-!
Schafhauser, Tikuisis and White, Nuclear C*-algebras: 99 problems,
arXiv:2506.10902v2, Problem XLIX.

Does there exist a unital simple separable nuclear C*-algebra A which contains
Cartan subalgebras both with and without relative uniform property Γ?

The answer is yes. The type below expands the tracial ultrapower relations
on bounded representatives for every free ultrafilter. Each local predicate
is a let binding, so the public type uses only Lean and Mathlib vocabulary.
-/

open Filter Topology
open scoped CStarAlgebra ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 4096 in
theorem stw_problem_XLIX :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A),
      let trace := fun τ : A →ₗ[ℂ] ℂ =>
        τ 1 = 1 ∧ (∀ x, ‖τ x‖ ≤ ‖x‖) ∧ (∀ x y, τ (x * y) = τ (y * x)) ∧
        ∀ x, 0 ≤ τ (star x * x)
      let cartan := fun D : StarSubalgebra ℂ A =>
        IsClosed (D : Set A) ∧
        (∀ a : A, a ∈ D ↔ ∀ d ∈ D, a * d = d * a) ∧
        Dense (Submodule.span ℂ {z : A | ∀ d ∈ D, z*d*star z ∈ D ∧ star z*d*z ∈ D} : Set A) ∧
        ∃ E : A →CP A, (∀ a, ‖E a‖ ≤ ‖a‖) ∧ (∀ a, E a ∈ D) ∧
          (∀ a ∈ D, E a = a) ∧ (∀ a, E (star a * a) = 0 → a = 0) ∧
          ∀ a ∈ D, ∀ b, E (a*b) = a * E b ∧ E (b*a) = E b * a
      let null₂ := fun (U : Filter ℕ) (x : ℕ → A) =>
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ τ : A →ₗ[ℂ] ℂ, trace τ →
          ‖τ (star (x n) * x n)‖ < ε
      let gamma := fun (U : Filter ℕ) (D : StarSubalgebra ℂ A) (S : Set A) =>
        ∀ k : ℕ, 0 < k → ∃ p : ℕ → Fin k → A,
          (∀ n i, p n i ∈ D) ∧ (∃ C : ℝ, ∀ n i, ‖p n i‖ ≤ C) ∧
          null₂ U (fun n => (∑ i, p n i) - 1) ∧
          ∀ i, null₂ U (fun n => star (p n i) - p n i) ∧
            null₂ U (fun n => p n i * p n i - p n i) ∧
            (∀ a : A, null₂ U (fun n => p n i * a - a * p n i)) ∧
            ∀ a ∈ S, ∀ τ : ℕ → A →ₗ[ℂ] ℂ, (∀ n, trace (τ n)) →
              Tendsto (fun n => k • τ n (a * p n i) - τ n a) U (𝓝 0)
      Nontrivial A ∧ TopologicalSpace.SeparableSpace A ∧
      (∀ I : Ideal A, I.IsTwoSided → IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) ∧
      (∀ F : Finset A, ∀ ε : ℝ, 0 < ε →
        ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
          FiniteDimensional ℂ B ∧
          ∃ (u : A →CP B) (v : B →CP A), (∀ a, ‖u a‖ ≤ ‖a‖) ∧ (∀ b, ‖v b‖ ≤ ‖b‖) ∧
            ∀ a ∈ F, ‖v (u a) - a‖ < ε) ∧
      (∃ τ, trace τ) ∧
      ∃ D B : StarSubalgebra ℂ A, cartan D ∧ cartan B ∧ D ≠ B ∧
        ∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ atTop →
          gamma ω D (D : Set A) ∧ ¬ gamma ω B (B : Set A) ∧
          gamma ω D Set.univ ∧ ¬ gamma ω B Set.univ := by
  let := XLIX.ambientOrder
  have := XLIX.ambientOrdered
  refine ⟨XLIX.Ambient, inferInstance, inferInstance, inferInstance, ?_,
    XLIX.ambient_separable, XLIX.ambient_simple, XLIX.ambient_nuclear, XLIX.ambient_trace,
    XLIX.good.alg, XLIX.bad.alg, XLIX.good_renault, XLIX.bad_renault, XLIX.distinct, ?_⟩
  · obtain ⟨τ,hτ⟩ := XLIX.ambient_trace
    refine ⟨1,0,fun h => ?_⟩
    have e := congrArg τ h
    rw [hτ.1, map_zero] at e
    exact one_ne_zero e
  · intro ω hω
    exact ⟨XLIX.good_ultra _ hω _, XLIX.bad_ultra _ _ XLIX.test_mem,
      XLIX.good_ultra _ hω _, XLIX.bad_ultra _ _ (Set.mem_univ _)⟩

#print axioms stw_problem_XLIX
