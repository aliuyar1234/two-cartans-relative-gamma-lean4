import Cartan.UltraGood

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra
variable {I H R X : Type} [Fintype I] [Fintype H] [Fintype R]
    [DecidableEq I] [DecidableEq H] [DecidableEq R] [TopologicalSpace X]

def kraus (r : (I × H) × H) : Mat (I × H) :=
  Matrix.single (r.1.1,r.2) r.1 (Bell.factor H)

theorem kraus_term [Nonempty H] (r : (I × H) × H) (a : Mat (I × H)) :
    star (kraus r) * a * kraus r =
      Matrix.single r.1 r.1 ((Fintype.card H : ℂ)⁻¹ * a (r.1.1,r.2) (r.1.1,r.2)) := by
  rw [kraus, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_mul_single,
    mul_right_comm, Bell.factor_norm]

theorem kraus_pin [Nonempty H] (a : Mat (I × H)) :
    pin a = ∑ r : (I × H) × H, star (kraus r) * a * kraus r := by
  ext i j
  simp only [Matrix.sum_apply, kraus_term, Fintype.sum_prod_type_right (α₁ := I × H),
    Matrix.single_apply, ite_and]
  simp [pin, block, Matrix.diagonal_apply, av, Finset.sum_ite_irrel, Finset.mul_sum]

theorem kraus_comm (r : (I × H) × H) (d : I → ℂ) :
    block H d * kraus r = kraus r * block H d := by
  ext ⟨i,u⟩ ⟨j,t⟩
  simp only [block, kraus, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply,
    Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul]
  split <;> first | rfl | grind [mul_comm]

def KrausForm {A : Type} [CStarAlgebra A] (E : A →ₗ[ℂ] A) (D : StarSubalgebra ℂ A) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (K : P → A),
    (∀ a, E a = ∑ r, star (K r) * a * K r) ∧ (∀ r d, d ∈ D → d * K r = K r * d)

theorem exp_form [CompactSpace X] [Nonempty H] (U : Change R (I × H)) :
    KrausForm (expectation (X := X) U) (diagAlg X U) := by
  let K (r : (I × H) × H) : Sect X R := ContinuousMap.const X (U.iso.symm (kraus r))
  have he (r : (I × H) × H) (x : X) : U.iso (K r x) = kraus r := U.iso.apply_symm_apply _
  refine ⟨(I × H) × H, inferInstance, K, ?_, ?_⟩
  · intro a
    apply ContinuousMap.ext
    intro x
    apply U.iso.injective
    change U.iso (expectation U a x) = U.iso (evalAt x (∑ r, star (K r) * a * K r))
    rw [expectation_apply, kraus_pin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = U.iso (star (K r x) * a x * K r x)
    rw [map_mul, map_mul, map_star, he]
  · intro r d hd
    apply ContinuousMap.ext
    intro x
    obtain ⟨b,hb⟩ := mem_diag.mp hd x
    apply U.iso.injective
    change U.iso (d x * K r x) = U.iso (K r x * d x)
    rw [map_mul, map_mul, he, ← hb, kraus_comm]

end XLIX
