import Cartan.Compress
import Cartan.Pinch
import Cartan.Cube

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

abbrev Vis (I H E : Type) [AddCommGroup H] := (I × W H) × E
abbrev Stage (I H : Type) [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] :=
  Sect (Cube I) (I × H)

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]

def slice (e : E) (w : W H) (y : Cube (Vis I H E)) : Cube I :=
  ⟨fun i => y.val ((i,w),e), fun i => y.property.1 ((i,w),e), fun i => y.property.2 ((i,w),e)⟩

omit [Fintype I] [Fintype H] [Fintype E] [DecidableEq I] [DecidableEq H] [DecidableEq E] in
theorem slice_cont (e : E) (w : W H) :
    Continuous (slice (I := I) e w) := by
  have hc : Continuous fun y : Cube (Vis I H E) => y.val := continuous_subtypeVal
  have hd : Continuous fun y : Cube (Vis I H E) => fun i : I => y.val ((i,w),e) :=
    continuous_pi fun i => (continuous_apply ((i,w),e)).comp hc
  exact hd.subtype_mk _

def duplicate (H E : Type) [AddCommGroup H] (x : Cube I) : Cube (Vis I H E) :=
  ⟨fun p => x.val p.1.1, fun p => x.property.1 p.1.1, fun p => x.property.2 p.1.1⟩

def sample (z : E → Option (Cube I)) (e : E) (w : W H) (y : Cube (Vis I H E)) : Cube I :=
  (z e).getD (slice e w y)

def ordinaryIndex (I H J : Type) : ((I × J) × H) ≃ ((I × H) × J) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rearrange (I H E T : Type) : ((I × E) × (H × T)) ≃ ((I × H) × (E × T)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def beta (H : Type) [Fintype H] [AddCommGroup H] [DecidableEq H] (z : Option (Cube I)) :
    Change ((I × H) × W H) ((I × W H) × H) :=
  match z with
  | none => Change.perm (ordinaryIndex I H (W H))
  | some _ => Bell.change I H

def rotate (H T : Type) [Fintype H] [AddCommGroup H] [DecidableEq H] [Fintype T] [DecidableEq T]
    (z : E → Option (Cube I)) :
    Change (((I × H) × W H) × (E × T)) (Vis I H E × (H × T)) :=
  (Change.blocks (fun p : E × T => beta H (z p.1))).trans
    (Change.perm (rearrange (I × W H) H E T))

def branch (z : E → Option (Cube I)) (e : E) (f : Stage I H) (y : Cube (Vis I H E)) :=
  (beta H (z e)).act (blockDiagonal fun w => f (sample z e w y))

omit [Fintype E] [DecidableEq E] in
theorem ordinary (z : E → Option (Cube I)) {e : E} (he : z e = none)
    (f : Stage I H) (y : Cube (Vis I H E)) (i j : I) (w w' : W H) (a b : H) :
    branch z e f y ((i,w),a) ((j,w'),b) =
      if w = w' then f (slice e w y) (i,a) (j,b) else 0 := by
  simp only [branch, sample, he, beta, Change.perm_act, blockDiagonal_apply]
  rfl

omit [Fintype E] [DecidableEq E] in
theorem point (z : E → Option (Cube I)) {e : E} {x : Cube I} (he : z e = some x)
    (f : Stage I H) (y : Cube (Vis I H E)) :
    branch z e f y = reveal (f x) := by
  simp only [branch, sample, he, beta]
  rfl

def rawStep (T : Type) [Fintype T] [DecidableEq T]
    (z : E → Option (Cube I)) (f : Stage I H) (y : Cube (Vis I H E)) :
    Mat (((I × H) × W H) × (E × T)) :=
  blockDiagonal fun p => blockDiagonal fun w => f (sample z p.1 w y)

omit [Fintype E] in
theorem rawStep_cont (z : E → Option (Cube I)) (f : Stage I H) :
    Continuous (rawStep T z f) := by
  refine continuous_matrix fun i j => ?_
  simp only [rawStep, blockDiagonal_apply]
  split
  · split
    · have hcont : Continuous fun y => sample z i.2.1 i.1.2 y := by
        unfold sample
        cases z i.2.1
        · exact slice_cont _ _
        · exact continuous_const
      exact (entry_cont f _ _).comp hcont
    · exact continuous_const
  · exact continuous_const

def connect (T : Type) [Fintype T] [DecidableEq T] (z : E → Option (Cube I)) :
    Stage I H →⋆ₐ[ℂ] Stage (Vis I H E) (H × T) where
  toFun f := ⟨fun y => (rotate H T z).iso (rawStep T z f y),
    (StarAlgEquiv.isometry (rotate H T z).iso).continuous.comp (rawStep_cont z f)⟩
  map_zero' := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z 0 y) = 0
    rw [show rawStep T z (0 : Stage I H) y = 0 by ext; simp [rawStep, blockDiagonal_apply], map_zero]
  map_one' := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z 1 y) = 1
    have h1 : blockDiagonal (fun _ : W H => (1 : Mat (I × H))) = 1 := blockDiagonal_one
    have h2 : blockDiagonal (fun _ : E × T => (1 : Mat ((I × H) × W H))) = 1 :=
      blockDiagonal_one
    simp only [rawStep, show ∀ x, (1 : Stage I H) x = 1 from fun _ => rfl, h1, h2, map_one]
  map_add' f g := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z (f + g) y) =
      (rotate H T z).iso (rawStep T z f y) + (rotate H T z).iso (rawStep T z g y)
    rw [← map_add]
    congr 1
    unfold rawStep
    rw [← blockDiagonal_add]
    exact congrArg blockDiagonal (funext fun _ => blockDiagonal_add _ _)
  map_mul' f g := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z (f * g) y) =
      (rotate H T z).iso (rawStep T z f y) * (rotate H T z).iso (rawStep T z g y)
    rw [← map_mul]
    congr 1
    unfold rawStep
    rw [← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun _ => blockDiagonal_mul _ _)
  map_star' f := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z (star f) y) = star ((rotate H T z).iso (rawStep T z f y))
    rw [← map_star]
    simp only [rawStep, Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose]
    rfl
  commutes' c := by
    apply ContinuousMap.ext
    intro y
    change (rotate H T z).iso (rawStep T z (algebraMap ℂ _ c) y) = algebraMap ℂ _ c
    rw [← AlgHomClass.commutes (rotate H T z).iso c]
    congr 1
    ext i j
    simp [rawStep, blockDiagonal_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.one_apply, Prod.ext_iff, mul_ite, ite_and]
    split_ifs <;> rfl

theorem next_apply (z : E → Option (Cube I)) (f : Stage I H) (y : Cube (Vis I H E))
    (p q : I × W H) (e e' : E) (a b : H) (t t' : T) :
    connect T z f y ((p,e),(a,t)) ((q,e'),(b,t')) =
      if e = e' ∧ t = t' then branch z e f y (p,a) (q,b) else 0 := by
  change (rotate H T z).act (rawStep T z f y) _ _ = _
  rw [rotate, Change.trans_act, rawStep, Change.blocks_act, Change.perm_act,
    blockDiagonal_apply]
  simp only [rearrange, Equiv.coe_fn_mk, Prod.mk.injEq, branch]

end XLIX
