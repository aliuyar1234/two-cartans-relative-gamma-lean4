import Cartan.Assembly
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

/-- The completely positive approximation property using finite-dimensional
C*-algebras as intermediates. -/
def Nuclear (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ F : Finset A, ∀ ε : ℝ, 0 < ε →
    ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
      FiniteDimensional ℂ B ∧
      ∃ (u : A →CP B) (v : B →CP A), (∀ a, ‖u a‖ ≤ ‖a‖) ∧ (∀ b, ‖v b‖ ≤ ‖b‖) ∧
        ∀ a ∈ F, ‖v (u a) - a‖ < ε

section
variable {A B D P : Type} [CStarAlgebra A] [CStarAlgebra B] [Fintype D]
    [PartialOrder B] [StarOrderedRing B]

abbrev CS (D A : Type) := CStarMatrix D D A

def gram (L : A →ₗ[ℂ] B) (x : D × D → A) : CS D B :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => L (∑ k, star (x (k,i)) * x (k,j)))

omit [PartialOrder B] [StarOrderedRing B] in
theorem gram_cont (L : A →L[ℂ] B) : Continuous (gram (D := D) L.toLinearMap) := by
  let f (x : D × D → A) : Matrix D D B :=
    Matrix.of fun i j => L (∑ k, star (x (k,i)) * x (k,j))
  have hf : Continuous f := by
    refine continuous_matrix fun i j => ?_
    simp only [f, Matrix.of_apply]
    fun_prop
  exact CStarMatrix.ofMatrixL.continuous.comp hf

omit [Fintype D] [PartialOrder B] [StarOrderedRing B] in
theorem cs_sum [Fintype P] (M : P → CS D B) (i j : D) :
    (∑ p, M p) i j = ∑ p, M p i j := Matrix.sum_apply i j Finset.univ M

omit [PartialOrder B] [StarOrderedRing B] in
theorem gram_sum [Fintype P] (L : A →ₗ[ℂ] B) (x : D × D → A) (f : P → A → B)
    (hl : ∀ i j k, L (star (x (k,i)) * x (k,j)) =
      ∑ p, star (f p (x (k,i))) * f p (x (k,j))) :
    gram L x = ∑ p, star (CStarMatrix.ofMatrix (Matrix.of fun i j => f p (x (i,j)))) *
      CStarMatrix.ofMatrix (Matrix.of fun i j => f p (x (i,j))) := by
  apply CStarMatrix.ext
  intro i j
  rw [cs_sum]
  change L (∑ k, star (x (k,i)) * x (k,j)) = _
  rw [map_sum]
  simp only [hl, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]

theorem gram_pos [Fintype P] (L : A →ₗ[ℂ] B) (x : D × D → A) (f : P → A → B)
    (hl : ∀ i j k, L (star (x (k,i)) * x (k,j)) =
      ∑ p, star (f p (x (k,i))) * f p (x (k,j))) :
    0 ≤ gram L x := by
  rw [gram_sum L x f hl]
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

variable [PartialOrder A] [StarOrderedRing A]

set_option synthInstance.maxSize 4096 in
def cp_of_gram (L : A →ₗ[ℂ] B) (h : ∀ k : ℕ, ∀ x : Fin k × Fin k → A, 0 ≤ gram L x) :
    A →CP B where
  toLinearMap := L
  map_cstarMatrix_nonneg' k M hM := by
    change 0 ≤ (CStarMatrix.mapₗ L) M
    have hh := StarOrderedRing.nonneg_iff.mp hM
    refine AddSubmonoid.closure_induction
      (motive := fun Z _ => 0 ≤ (CStarMatrix.mapₗ L) Z) ?_
      (by rw [map_zero]) (by intro a b _ _ ha hb; rw [map_add]; exact add_nonneg ha hb) hh
    rintro _ ⟨N,rfl⟩
    rw [CStarMatrix.mapₗ_apply]
    have he : (star N * N).map L = gram L (fun p : Fin k × Fin k => N p.1 p.2) := by
      apply CStarMatrix.ext
      intro i j
      simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        gram, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    rw [he]
    exact h _ _

end

theorem finite_stage_density {D : Type} [Fintype D] (N : ℕ)
    (P : (D → Ambient) → Prop) (hc : IsClosed {x | P x})
    (hs : ∀ m ≥ N, ∀ x : D → system m, P (fun i => tower.limIota m (x i))) :
    ∀ x, P x := by
  intro x
  suffices x ∈ closure {y | P y} by rwa [hc.closure_eq] at this
  refine Metric.mem_closure_iff.mpr (fun δ hδ => ?_)
  obtain ⟨n,hn⟩ := tower.approx_finite (Finset.univ.image x)
    (show (0:ℝ) < δ / 2 by positivity)
  let m := max N n
  choose a ha using fun i : D => hn m (le_max_right N n) (x i)
    (Finset.mem_image_of_mem x (Finset.mem_univ _))
  refine ⟨_, hs m (le_max_left N n) a, lt_of_le_of_lt ?_ (half_lt_self hδ)⟩
  rw [dist_comm, dist_pi_le_iff (by positivity)]
  intro i
  rw [dist_eq_norm]
  exact (ha i).le

end XLIX
