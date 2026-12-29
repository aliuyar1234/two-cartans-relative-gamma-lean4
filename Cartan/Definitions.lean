import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Tactic

/-! Local formulas for Cartan inclusions and uniform property Γ. -/
noncomputable section
open scoped ComplexOrder
namespace XLIX

variable {A : Type} [CStarAlgebra A]

/-- A positive, normalized, contractive trace. -/
def Tracial (τ : A →ₗ[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧ (∀ x, ‖τ x‖ ≤ ‖x‖) ∧ (∀ x y, τ (x * y) = τ (y * x)) ∧
  ∀ x, 0 ≤ τ (star x * x)

def Normalizes (D : StarSubalgebra ℂ A) (z : A) : Prop :=
  ∀ d ∈ D, z * d * star z ∈ D ∧ star z * d * z ∈ D

/-- A norm one projection onto a unital subalgebra gives its conditional expectation. -/
def Cartan (D : StarSubalgebra ℂ A) : Prop :=
  IsClosed (D : Set A) ∧
  (∀ a : A, a ∈ D ↔ ∀ d ∈ D, a * d = d * a) ∧
  Dense (Submodule.span ℂ {z | Normalizes D z} : Set A) ∧
  ∃ E : A →ₗ[ℂ] A, (∀ a, ‖E a‖ ≤ ‖a‖) ∧ (∀ a, E a ∈ D) ∧
    (∀ d ∈ D, E d = d) ∧ (∀ a, E (star a * a) = 0 → a = 0)

/-- Local trace splitting. The test set is the diagonal for KLTV and the whole
algebra for the stronger formulation. The norm inequality on 2p - 1 says that
each self-adjoint lift is a positive contraction. -/
def Gamma (D : StarSubalgebra ℂ A) (S : Set A) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ F : Finset A, ∀ ε : ℝ, 0 < ε →
  ∃ p : Fin k → A,
    (∀ i, p i ∈ D ∧ IsSelfAdjoint (p i) ∧ ‖p i + p i - 1‖ ≤ 1) ∧
    ∀ τ : A →ₗ[ℂ] ℂ, Tracial τ →
      ‖τ (star ((∑ i, p i) - 1) * ((∑ i, p i) - 1))‖ < ε ∧
      ∀ i, ‖τ (p i - p i * p i)‖ < ε ∧
        ∀ a ∈ F, ‖τ (star (p i * a - a * p i) * (p i * a - a * p i))‖ < ε ∧
          (a ∈ S → ‖k • τ (a * p i) - τ a‖ < ε)

/-- A single test that prevents halving, with no centrality hypothesis. -/
def Obstructs (B : StarSubalgebra ℂ A) (b : A) : Prop :=
  b ∈ B ∧ ∀ v ∈ B, IsSelfAdjoint v → ‖v‖ ≤ 1 → ∀ η : ℝ, 0 < η →
    ∃ τ : A →ₗ[ℂ] ℂ, Tracial τ ∧ ‖τ (v * v - b * v)‖ ≤ 1 / 4 + η

theorem Obstructs.not_gamma {B : StarSubalgebra ℂ A} {b : A} (h : Obstructs B b)
    {S : Set A} (hb : b ∈ S) : ¬ Gamma B S := by
  intro hΓ
  obtain ⟨p, hp, hall⟩ := hΓ 2 (by decide) {b} (1 / 10) (by norm_num)
  let x := p 0
  let v := x + x - 1
  obtain ⟨hx, hsa, hn⟩ := hp 0
  obtain ⟨τ, hτ, hsmall⟩ := h.2 v (B.sub_mem (B.add_mem hx hx) B.one_mem)
    ((hsa.add hsa).sub (IsSelfAdjoint.one A)) hn (1 / 8) (by norm_num)
  have hp0 : ‖τ (x - x * x)‖ < 1 / 10 := ((hall τ hτ).2 0).1
  have hb0 : ‖2 • τ (b * x) - τ b‖ < 1 / 10 :=
    (((hall τ hτ).2 0).2 b (Finset.mem_singleton_self b)).2 hb
  have hid : (1 : ℂ) = τ (v * v - b * v) + 4 * τ (x - x * x) +
      (2 • τ (b * x) - τ b) := by
    dsimp [v]
    simp only [sub_mul, add_mul, mul_add, mul_sub, mul_one, one_mul, map_add, map_sub,
      hτ.1, two_smul]
    ring
  have hnorm := norm_add_le (τ (v * v - b * v) + 4 * τ (x - x * x))
    (2 • τ (b * x) - τ b)
  rw [← hid, norm_one] at hnorm
  have haux := norm_add_le (τ (v * v - b * v)) (4 * τ (x - x * x))
  rw [norm_mul] at haux
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at haux
  linarith

end XLIX
