import Cartan.Copies
import Cartan.BadEstimate
import Cartan.CartanLimit
import Cartan.BadLimit
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator
open GroupApproximation GroupApproximation.LIX XLIX

noncomputable section
namespace XLIX

def copies (n : ℕ) := (Nat.unpair n).1 + 1

instance (n : ℕ) : NeZero (copies n) := ⟨Nat.succ_ne_zero _⟩

theorem copies_often {k : ℕ} (hk : 0 < k) (N : ℕ) : ∃ n ≥ N, copies n = k := by
  refine ⟨Nat.pair (k-1) N, Nat.right_le_pair _ _, ?_⟩
  rw [copies, Nat.unpair_pair]
  exact Nat.sub_add_cancel hk

/-- Finite data for both coordinate systems, and the same fixed test at each level. -/
structure Level (n : ℕ) where
  I : Type
  H : Type
  B : Type
  [fi : Fintype I]
  [fh : Fintype H]
  [fb : Fintype B]
  [di : DecidableEq I]
  [dh : DecidableEq H]
  [db : DecidableEq B]
  [ni : Nonempty I]
  [nb : Nonempty B]
  [ah : AddCommGroup H]
  basis : Change (I × H) (B × Unit)
  b : Stage I H
  hb : Witness n b

attribute [instance] Level.fi Level.fh Level.fb Level.di Level.dh Level.db Level.ni Level.nb Level.ah

namespace Level
variable {n : ℕ} (L : Level n)

abbrev R := L.I × L.H
abbrev X := Cube L.I
abbrev A := Stage L.I L.H
abbrev bad := diagAlg L.X (std L.I L.H)
abbrev good := diagAlg L.X L.basis
abbrev eb := expectation (X := L.X) (std L.I L.H)
abbrev eg := expectation (X := L.X) L.basis
abbrev mb := monomials L.X (std L.I L.H)
abbrev mg := monomials L.X L.basis

theorem separable : TopologicalSpace.SeparableSpace L.A := by infer_instance

end Level

structure Edge {n : ℕ} (L : Level n) (M : Level (n+1)) where
  φ : L.A →⋆ₐ[ℂ] M.A
  injective : Function.Injective φ
  pb : ∀ a ∈ L.bad, φ a ∈ M.bad
  pg : ∀ a ∈ L.good, φ a ∈ M.good
  compb : ∀ a, M.eb (φ a) = φ (L.eb a)
  compg : ∀ a, M.eg (φ a) = φ (L.eg a)
  monb : ∀ a ∈ L.mb, φ a ∈ M.mb
  mong : ∀ a ∈ L.mg, φ a ∈ M.mg
  test : φ L.b = M.b
  divides : Split (R := L.A) (S := M.A) φ M.good (copies n)
  proj : M.X → L.X
  onto : Function.Surjective proj
  metric : ∀ y w, dist (proj y) (proj w) ≤ dist y w
  incl : L.R ↪ M.R
  recover : ∀ a y, (φ a y).submatrix incl incl = a (proj y)
  points : ∀ x : L.X, ∃ z : L.X, dist x z < 1 / ((n:ℝ) + 1) ∧
    (∀ a, a z ≠ 0 → IsFull (φ a)) ∧
    (∀ a, ‖a z - pin (a z)‖ ≤ ‖off (φ a default)‖)

theorem net (n : ℕ) (I : Type) [Fintype I] :
    ∃ z : Finset (Cube I), ∀ x : Cube I, ∃ i : z, dist x i.val < 1 / ((n:ℝ) + 1) := by
  let r : ℝ := 1 / ((n:ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨z,hz⟩ := (isCompact_univ (X := Cube I)).elim_finite_subcover
    (fun x => Metric.ball x r) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨z, fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hz (Set.mem_univ x))
  exact ⟨⟨i,hi⟩, hx⟩

def first : Level 0 where
  I := Unit
  H := Unit
  B := Unit
  basis := Change.refl _
  b := ⟨fun x => block Unit (coord x), by
    refine continuous_matrix fun i j => ?_
    have h : Continuous fun x : Cube Unit => x.val := continuous_subtypeVal
    simp only [block, Matrix.diagonal_apply, coord]
    split
    · exact ((continuous_apply _).comp h).ofReal
    · exact continuous_const⟩
  hb := by
    refine ⟨coord, fun _ => rfl, coord_bound, ?_⟩
    intro x
    simp [budget]

end XLIX
