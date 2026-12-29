import Cartan.GoodStep

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

section
variable {R S T : Type} [CStarAlgebra R] [CStarAlgebra S] [Nontrivial S] [Fintype T]

theorem projection_bounds {p : S} (ha : IsSelfAdjoint p) (hp : p * p = p) :
    ‖p + p - 1‖ ≤ 1 ∧ ‖p‖ ≤ 1 := by
  have he : ‖p‖ = ‖p‖ * ‖p‖ := by rw [← CStarRing.norm_star_mul_self, ha.star_eq, hp]
  have hs : IsSelfAdjoint (p + p - 1) := (ha.add ha).sub (IsSelfAdjoint.one _)
  have he' : ‖p + p - 1‖ * ‖p + p - 1‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, hs.star_eq]
    have h : (p+p-1)*(p+p-1) = 1 := by
      simp only [sub_mul, add_mul, mul_sub, mul_add, hp, mul_one, one_mul]
      abel
    rw [h, norm_one]
  constructor <;> nlinarith

theorem split_of_copies {k : ℕ} (e : Fin k ≃ T)
    (φ : R →⋆ₐ[ℂ] S) (D : StarSubalgebra ℂ S) (u : T → T → S)
    (hm : ∀ t s r, u t s * u s r = u t r)
    (hc : ∀ t s a, u t s * φ a = φ a * u t s)
    (hd : ∀ t, u t t ∈ D) (hs : ∀ t, IsSelfAdjoint (u t t)) (hu : ∑ t, u t t = 1) :
    Split φ D k := by
  have hsum : ∑ i, u (e i) (e i) = 1 := (Equiv.sum_comp e (fun t => u t t)).trans hu
  refine ⟨fun i => u (e i) (e i), hsum, fun i => ?_⟩
  have hb := projection_bounds (hs (e i)) (hm (e i) (e i) (e i))
  refine ⟨hd _, hs _, hb.1, hb.2, hm _ _ _, hc _ _, ?_⟩
  intro τ hτ a
  have he (j : Fin k) : τ (φ a * u (e i) (e i)) = τ (φ a * u (e j) (e j)) := by
    rw [← hm (e i) (e j) (e i), ← mul_assoc, hτ.2.2.1, ← mul_assoc, hc,
      mul_assoc, hm]
  calc
    k • τ (φ a * u (e i) (e i)) = ∑ _j : Fin k, τ (φ a * u (e i) (e i)) := by simp
    _ = ∑ j : Fin k, τ (φ a * u (e j) (e j)) := Finset.sum_congr rfl fun j _ => he j
    _ = τ (φ a) := by rw [← map_sum, ← Finset.mul_sum, hsum, mul_one]
end

variable {L T X R : Type} [Fintype L] [DecidableEq L] [Fintype T] [DecidableEq T]
    [TopologicalSpace X] [Fintype R] [DecidableEq R]

def copyUnit (L : Type) [DecidableEq L] (t s : T) : Mat ((L × T) × Unit) :=
  Matrix.of fun i j => if i.1.1 = j.1.1 ∧ i.1.2 = t ∧ j.1.2 = s then 1 else 0

theorem copy_left (t s : T) (a : Mat ((L × T) × Unit)) (i j : L) (u v : T) :
    (copyUnit L t s * a) ((i,u),()) ((j,v),()) =
      if u = t then a ((i,s),()) ((j,v),()) else 0 := by
  simp [copyUnit, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, ite_mul, Finset.sum_ite_irrel]

theorem copy_right (t s : T) (a : Mat ((L × T) × Unit)) (i j : L) (u v : T) :
    (a * copyUnit L t s) ((i,u),()) ((j,v),()) =
      if v = s then a ((i,u),()) ((j,t),()) else 0 := by
  simp [copyUnit, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, mul_ite, Finset.sum_ite_irrel]

theorem copy_mul (t s r : T) : copyUnit L t s * copyUnit L s r = copyUnit L t r := by
  ext ⟨⟨i,u⟩,⟨⟩⟩ ⟨⟨j,v⟩,⟨⟩⟩
  rw [copy_left]
  simp only [copyUnit, Matrix.of_apply, true_and]
  split_ifs <;> first | rfl | tauto

omit [Fintype L] [Fintype T] in
theorem copy_block (t : T) :
    copyUnit L t t = block Unit (fun i : L × T => if i.2 = t then 1 else 0) := by
  ext ⟨⟨i,u⟩,⟨⟩⟩ ⟨⟨j,v⟩,⟨⟩⟩
  simp only [copyUnit, Matrix.of_apply, block_apply, Prod.mk.injEq, and_true]
  split_ifs <;> first | rfl | grind

omit [Fintype L] in
theorem copy_sum : ∑ t : T, copyUnit L t t = 1 := by
  ext ⟨⟨i,u⟩,⟨⟩⟩ ⟨⟨j,v⟩,⟨⟩⟩
  by_cases hi : i = j
  · subst j
    simp [copyUnit, Matrix.sum_apply, ite_and, Matrix.one_apply, eq_comm]
  · simp [copyUnit, Matrix.sum_apply, hi]

def units (U : Change R ((L × T) × Unit)) (t s : T) : Sect X R :=
  ContinuousMap.const X (U.iso.symm (copyUnit L t s))

theorem units_apply (U : Change R ((L × T) × Unit)) (t s : T) (x : X) :
    U.iso (units U t s x) = copyUnit L t s := U.iso.apply_symm_apply _

theorem units_mul (U : Change R ((L × T) × Unit)) (t s r : T) :
    units U t s * units U s r = (units U t r : Sect X R) := by
  apply ContinuousMap.ext
  intro x
  change U.iso.symm (copyUnit L t s) * U.iso.symm (copyUnit L s r) =
    U.iso.symm (copyUnit L t r)
  rw [← map_mul, copy_mul]

theorem units_sa (U : Change R ((L × T) × Unit)) (t : T) :
    IsSelfAdjoint (units U t t : Sect X R) := by
  have h : IsSelfAdjoint (copyUnit L t t) := by
    unfold IsSelfAdjoint
    ext ⟨⟨i,u⟩,⟨⟩⟩ ⟨⟨j,v⟩,⟨⟩⟩
    simp [copyUnit, eq_comm, and_comm, apply_ite]
  exact ContinuousMap.ext (fun _ => (h.map U.iso.symm).star_eq)

theorem units_sum (U : Change R ((L × T) × Unit)) :
    ∑ t, (units U t t : Sect X R) = 1 := by
  apply ContinuousMap.ext
  intro x
  change evalAt x (∑ t, units U t t) = 1
  rw [map_sum]
  change ∑ t, U.iso.symm (copyUnit L t t) = 1
  rw [← map_sum, copy_sum, map_one]

theorem units_mem (U : Change R ((L × T) × Unit)) (t : T) :
    units U t t ∈ diagAlg X U := by
  apply mem_diag.mpr
  intro x
  rw [units_apply, copy_block]
  exact ⟨_,rfl⟩

end XLIX

namespace XLIX

open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]
variable [Fintype B] [DecidableEq B]

theorem next_split [Nonempty T] [Nonempty I] [Nonempty E]
    {k : ℕ} (e : Fin k ≃ T) (z : E → Option (Cube I)) (V : Change (I × H) (B × Unit)) :
    Split (R := Stage I H) (S := Stage (Vis I H E) (H × T)) (connect (H := H) T z) (diagAlg (Cube (Vis I H E)) (liftBasis T z V)) k := by
  let U := liftBasis T z V
  refine split_of_copies e _ _ (units U) (units_mul U) ?_ (units_mem U)
    (units_sa U) (units_sum U)
  intro t s f
  apply ContinuousMap.ext
  intro y
  apply (show Function.Injective (fun a => U.iso a) from U.iso.injective)
  change U.iso (units U t s y * connect T z f y) = U.iso (connect T z f y * units U t s y)
  rw [map_mul, map_mul, units_apply]
  ext ⟨⟨⟨⟨i,w⟩,a⟩,u⟩,⟨⟩⟩ ⟨⟨⟨⟨j,v⟩,b⟩,r⟩,⟨⟩⟩
  rw [copy_left, copy_right]
  unfold U
  rw [lift_apply, lift_apply]
  split_ifs <;> first | rfl | grind

end XLIX
