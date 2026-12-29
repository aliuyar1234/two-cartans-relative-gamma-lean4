import GroupApproximation.Analysis.LIXLimitTower
import GroupApproximation.Analysis.CStarCompletionCoe

/-
Adapted from SauersML, group-approximation, under Apache-2.0.
Only the construction of the completed limit and dense stages is used here.
-/
namespace GroupApproximation
namespace LIX
universe u
noncomputable section

namespace CStarTower

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]

/-- The inductive limit of the tower: the completion of its algebraic colimit.  This is a unital
C⋆-algebra by `CStarCompletion.completionCStarAlgebra`. -/
abbrev Limit (T : CStarTower A) : Type u := UniformSpace.Completion T.Colim

variable (T : CStarTower A)

/-! ### The canonical maps into the limit -/

/-- The canonical map of level `i` into the limit. -/
def limIota (i : ℕ) : A i →⋆ₐ[ℂ] T.Limit :=
  (CStarCompletion.coeStarAlgHom T.Colim).comp (T.iota i)

theorem limIota_apply (i : ℕ) (a : A i) :
    T.limIota i a = CStarCompletion.coeStarAlgHom T.Colim (T.iota i a) := rfl

@[simp] theorem norm_limIota (i : ℕ) (a : A i) : ‖T.limIota i a‖ = ‖a‖ := by
  rw [T.limIota_apply, CStarCompletion.norm_coeStarAlgHom, T.norm_iota]

theorem limIota_isometry (i : ℕ) : Isometry (T.limIota i) :=
  AddMonoidHomClass.isometry_of_norm _ (T.norm_limIota i)

theorem limIota_injective (i : ℕ) : Function.Injective (T.limIota i) :=
  (T.limIota_isometry i).injective

@[simp] theorem limIota_climb {k i : ℕ} (h : k ≤ i) (a : A k) :
    T.limIota i (T.climb i k a) = T.limIota k a := by
  rw [T.limIota_apply, T.limIota_apply, T.iota_climb h]

/-- Compatibility with the connecting maps in its literal successor form: `ι_{i+1} ∘ φ_i = ι_i`. -/
@[simp] theorem limIota_succHom (i : ℕ) (a : A i) :
    T.limIota (i + 1) (T.succHom i a) = T.limIota i a := by
  rw [T.limIota_apply, T.limIota_apply, T.iota_succHom]

theorem limIota_climbHom {k i : ℕ} (h : k ≤ i) (a : A k) :
    T.limIota i (T.climbHom h a) = T.limIota k a :=
  T.limIota_climb h a

instance instNontrivialLimit [Nontrivial (A 0)] : Nontrivial T.Limit :=
  (T.limIota_injective 0).nontrivial

/-! ### The stages -/

/-- The `i`-th stage of the limit: the image of `A i`, a unital ⋆-subalgebra. -/
def stage (i : ℕ) : StarSubalgebra ℂ T.Limit := (T.limIota i).range

theorem mem_stage_iff {i : ℕ} {x : T.Limit} :
    x ∈ T.stage i ↔ ∃ a : A i, T.limIota i a = x := Iff.rfl

theorem limIota_mem_stage (i : ℕ) (a : A i) : T.limIota i a ∈ T.stage i := ⟨a, rfl⟩

theorem coe_stage (i : ℕ) : (T.stage i : Set T.Limit) = Set.range (T.limIota i) := rfl

/-- Each stage is closed: it is the image of a complete space under an isometry. -/
theorem isClosed_stage (i : ℕ) : IsClosed ((T.stage i : Set T.Limit)) := by
  rw [T.coe_stage]
  exact (T.limIota_isometry i).isClosedEmbedding.isClosed_range

theorem stage_mono : Monotone T.stage := by
  intro k i h x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨T.climb i k a, T.limIota_climb h a⟩

/-- The stages exhaust the limit. -/
theorem dense_iUnion_stage : Dense (⋃ i, (T.stage i : Set T.Limit)) := by
  intro x
  refine closure_mono ?_ (CStarCompletion.denseRange_coeStarAlgHom T.Colim x)
  rintro y ⟨z, rfl⟩
  obtain ⟨i, a, rfl⟩ := T.exists_iota z
  exact Set.mem_iUnion.mpr ⟨i, T.limIota_mem_stage i a⟩

end CStarTower
end
end LIX
end GroupApproximation
