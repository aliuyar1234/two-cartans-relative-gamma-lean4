import Cartan.Step

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]

def ordIndex (e : E) (w : W H) (t : T) : (I × H) ↪ (Vis I H E × (H × T)) where
  toFun p := (((p.1,w),e),(p.2,t))
  inj' := by rintro ⟨i,a⟩ ⟨j,b⟩ h; simpa using h

def ptIndex (e : E) (t : T) : ((I × W H) × H) ↪ (Vis I H E × (H × T)) where
  toFun p := ((p.1,e),(p.2,t))
  inj' := by rintro ⟨i,a⟩ ⟨j,b⟩ h; simpa using h

theorem ordCorner (z : E → Option (Cube I)) {e : E} (he : z e = none)
    (w : W H) (t : T) (f : Stage I H) (y : Cube (Vis I H E)) :
    (connect T z f y).submatrix (ordIndex e w t) (ordIndex e w t) = f (slice e w y) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change connect T z f y (((i,w),e),(a,t)) (((j,w),e),(b,t)) = _
  rw [next_apply, ite_eq_left ⟨rfl,rfl⟩, ordinary z he, ite_eq_left rfl]

theorem ptCorner (z : E → Option (Cube I)) {e : E} {x : Cube I} (he : z e = some x)
    (t : T) (f : Stage I H) (y : Cube (Vis I H E)) :
    (connect T z f y).submatrix (ptIndex e t) (ptIndex e t) = reveal (f x) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change connect T z f y ((i,e),(a,t)) ((j,e),(b,t)) = _
  rw [next_apply, ite_eq_left ⟨rfl,rfl⟩, point z he]

theorem connect_inj [Nonempty T] (z : E → Option (Cube I)) {e : E} (he : z e = none) :
    Function.Injective (connect (H := H) T z) := by
  intro f g h
  apply ContinuousMap.ext
  intro x
  let t := Classical.arbitrary T
  have hc := ordCorner z he (0 : W H) t f (duplicate H E x)
  rw [h, ordCorner z he] at hc
  exact hc.symm

theorem reveal_le [Nonempty I] (a : Mat (I × H)) : ‖a‖ ≤ ‖reveal a‖ := by
  rw [reveal, Change.norm_act]
  exact diag_block_bound (fun _ : W H => a) 0

theorem off_reveal (a : Mat (I × H)) : off (reveal a) = reveal (a - pin a) := by
  have he : reveal (a - pin a) = reveal a - pin (reveal a) := by
    rw [reveal_diag]
    change (Bell.change I H).iso (blockDiagonal fun _ => a - pin a) =
      (Bell.change I H).iso _ - (Bell.change I H).iso _
    rw [← map_sub]
    congr 1
    exact blockDiagonal_sub _ _
  rw [he, reveal_diag, pin, reveal_block]
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j
  · subst j; simp [off, reveal_self, block_apply]
  · simp [off, block_apply, h]

theorem off_corner (z : E → Option (Cube I)) {e : E} {x : Cube I} (he : z e = some x)
    (t : T) (f : Stage I H) (y : Cube (Vis I H E)) :
    (off (connect T z f y)).submatrix (ptIndex e t) (ptIndex e t) = reveal (f x - pin (f x)) := by
  rw [← off_reveal, ← ptCorner z he t f y]
  ext ⟨i,a⟩ ⟨j,b⟩
  change (if (i,e) = (j,e) then 0 else connect T z f y ((i,e),(a,t)) ((j,e),(b,t))) =
    if i = j then 0 else connect T z f y ((i,e),(a,t)) ((j,e),(b,t))
  simp

theorem pt_off_le [Nonempty I] (z : E → Option (Cube I)) {e : E} {x : Cube I}
    (he : z e = some x) (t : T) (f : Stage I H) (y : Cube (Vis I H E)) :
    ‖f x - pin (f x)‖ ≤ ‖off (connect T z f y)‖ := by
  apply (reveal_le _).trans
  rw [← off_corner z he t f y]
  exact sub_bound _ _

theorem pt_full [Nonempty I] [Nonempty T] (z : E → Option (Cube I)) {e : E} {x : Cube I}
    (he : z e = some x) (f : Stage I H) (hne : f x ≠ 0) :
    GroupApproximation.LIX.IsFull (connect T z f) := by
  have hv : reveal (f x) ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_le (reveal_le _))
  have hk : ∃ i j, reveal (f x) i j ≠ 0 := by
    by_contra! h
    exact hv (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hk
  let t := Classical.arbitrary T
  apply full_of_entry _ (ptIndex e t i) (ptIndex e t j) _ hij
  intro y
  exact congrArg (fun m => m i j) (ptCorner z he t f y)

end XLIX
