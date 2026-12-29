import Cartan.Reveal
import Cartan.GoodLimit

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {X I H R S : Type} [TopologicalSpace X] [Fintype I] [Fintype H] [Fintype R]
    [DecidableEq I] [DecidableEq H] [DecidableEq R]

abbrev Sect (X R : Type) [TopologicalSpace X] [Fintype R] [DecidableEq R] :=
  C(X, Mat R)

def evalAt (x : X) : Sect X R →⋆ₐ[ℂ] Mat R where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

def traceAt (x : X) : Sect X R →ₗ[ℂ] ℂ := (ntr R).comp (evalAt x).toLinearMap

theorem traceAt_tracial [CompactSpace X] [Nonempty R] (x : X) : Tracial (traceAt (R := R) x) :=
  Tracial.pull (R := Sect X R) (S := Mat R) (τ := ntr R) (ntr_tracial (J := R)) (evalAt x)

theorem entry_cont (f : Sect X R) (i j : R) : Continuous fun x => f x i j :=
  (continuous_apply j).comp ((continuous_apply i).comp f.continuous)

def blockAlg (I H : Type) [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] :
    StarSubalgebra ℂ (Mat (I × H)) where
  carrier := Set.range (block H (I := I))
  zero_mem' := ⟨0, diagonal_zero⟩
  one_mem' := ⟨1, diagonal_one⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b, (diagonal_add _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b, (diagonal_mul_diagonal _ _).symm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, ?_⟩
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [block_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, mul_ite]
  star_mem' := by
    rintro _ ⟨a,rfl⟩
    refine ⟨fun i => star (a i), ?_⟩
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j; simp [block_apply, eq_comm, apply_ite]; split <;> tauto
    · simp [block_apply, h, Ne.symm h]

def diagAlg (X : Type) [TopologicalSpace X] (U : Change R (I × H)) :
    StarSubalgebra ℂ (Sect X R) :=
  ⨅ x : X, (blockAlg I H).comap (U.iso.toStarAlgHom.comp (evalAt x))

theorem mem_diag {U : Change R (I × H)} {a : Sect X R} :
    a ∈ diagAlg X U ↔ ∀ x, ∃ d : I → ℂ, block H d = U.iso (a x) := by
  rw [diagAlg, StarSubalgebra.mem_iInf]
  rfl

theorem diag_comm (U : Change R (I × H))
    (a : Sect X R) (ha : a ∈ diagAlg X U) (b : Sect X R) (hb : b ∈ diagAlg X U) :
    a * b = b * a := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨d,hd⟩ := mem_diag.mp ha x
  obtain ⟨e,he⟩ := mem_diag.mp hb x
  apply U.iso.injective
  change U.iso (a x * b x) = U.iso (b x * a x)
  rw [map_mul, map_mul, ← hd, ← he]
  simp only [block, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

def expM (U : Change R (I × H)) : Mat R →ₗ[ℂ] Mat R :=
  U.iso.symm.toLinearEquiv.toLinearMap.comp (pinLinear.comp U.iso.toLinearEquiv.toLinearMap)

theorem expM_bound (U : Change R (I × H)) (a : Mat R) : ‖expM U a‖ ≤ ‖a‖ := by
  change ‖U.symm.act (pin (U.act a))‖ ≤ ‖a‖
  rw [Change.norm_act]
  exact (pin_le _).trans_eq (U.norm_act a)

def expectation (U : Change R (I × H)) : Sect X R →ₗ[ℂ] Sect X R where
  toFun f := ⟨fun x => expM U (f x),
    ((expM U).mkContinuous 1 (by simpa only [one_mul] using expM_bound U)).continuous.comp
      f.continuous⟩
  map_add' f g := ContinuousMap.ext fun x => map_add (expM U) (f x) (g x)
  map_smul' c f := ContinuousMap.ext fun x => map_smul (expM U) c (f x)

theorem expectation_apply (U : Change R (I × H)) (f : Sect X R) (x : X) :
    U.iso (expectation U f x) = pin (U.iso (f x)) :=
  U.iso.apply_symm_apply _

theorem expectation_contract [CompactSpace X] (U : Change R (I × H)) (f : Sect X R) :
    ‖expectation U f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x =>
    (expM_bound U (f x)).trans (f.norm_coe_le_norm x)

theorem expectation_into (U : Change R (I × H)) (f : Sect X R) : expectation U f ∈ diagAlg X U :=
  mem_diag.mpr fun x => ⟨av (U.iso (f x)), (expectation_apply U f x).symm⟩

theorem expectation_fixed [Nonempty H] (U : Change R (I × H)) (f : Sect X R)
    (hf : f ∈ diagAlg X U) : expectation U f = f := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨d, hd⟩ := mem_diag.mp hf x
  apply U.iso.injective
  change U.iso (expectation U f x) = U.iso (f x)
  rw [expectation_apply, ← hd, pin_block]

theorem expectation_trace [Nonempty H] (U : Change R (I × H)) (x : X) (f : Sect X R) :
    traceAt x (expectation U f) = traceAt x f := by
  change (Fintype.card R : ℂ)⁻¹ * (U.symm.act (pin (U.act (f x)))).trace =
    (Fintype.card R : ℂ)⁻¹ * (f x).trace
  rw [Change.trace_act, trace_pin, Change.trace_act]

variable [AddCommGroup H]

def monomials (X : Type) [TopologicalSpace X] (U : Change R (I × H)) : Set (Sect X R) :=
  {f | ∀ x, MonoBlock (U.iso (f x))}

theorem monomial_normal [CompactSpace X] (U : Change R (I × H)) (f : Sect X R) (hf : f ∈ monomials X U) :
    Normalizes (diagAlg X U) f := by
  intro d hd
  constructor
  · apply mem_diag.mpr
    intro x
    obtain ⟨a,ha⟩ := mem_diag.mp hd x
    obtain ⟨r, hr⟩ := (hf x).conj a
    refine ⟨r, ?_⟩
    simp only [_root_.mul_apply, show (star f) x = star (f x) from rfl, map_mul, map_star, ← ha, hr]
  · apply mem_diag.mpr
    intro x
    obtain ⟨a,ha⟩ := mem_diag.mp hd x
    obtain ⟨r, hr⟩ := (hf x).star_mem.conj a
    rw [star_star] at hr
    refine ⟨r, ?_⟩
    simp only [_root_.mul_apply, show (star f) x = star (f x) from rfl, map_mul, map_star, ← ha, hr]

end XLIX
