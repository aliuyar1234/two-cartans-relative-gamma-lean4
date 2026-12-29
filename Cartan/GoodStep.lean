import Cartan.BadNormal

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]
variable [Fintype B] [DecidableEq B]

abbrev Full (B H E T : Type) [AddCommGroup H] := Vis B H E × T

def unpack (B H E T : Type) [AddCommGroup H] :
    (Full B H E T × Unit) ≃ (((B × Unit) × W H) × (E × T)) where
  toFun p := (((p.1.1.1.1,p.2),p.1.1.1.2),(p.1.1.2,p.1.2))
  invFun q := ((((q.1.1.1,q.1.2),q.2.1),q.2.2),q.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def liftBasis (T : Type) [Fintype T] [DecidableEq T] (z : E → Option (Cube I))
    (V : Change (I × H) (B × Unit)) : Change (Vis I H E × (H × T)) (Full B H E T × Unit) :=
  (rotate H T z).symm.trans
    ((Change.blocks fun _ : E × T => Change.blocks fun _ : W H => V).trans
      (Change.perm (unpack B H E T)))

theorem lift_apply (z : E → Option (Cube I)) (V : Change (I × H) (B × Unit))
    (f : Stage I H) (y : Cube (Vis I H E))
    (i j : B) (w v : W H) (e d : E) (t s : T) (u u' : Unit) :
    (liftBasis T z V).iso (connect T z f y) ((((i,w),e),t),u) ((((j,v),d),s),u') =
      if e = d ∧ t = s ∧ w = v then V.iso (f (sample z e w y)) (i,u) (j,u') else 0 := by
  change (liftBasis T z V).act ((rotate H T z).act (rawStep T z f y)) _ _ = _
  rw [liftBasis, Change.trans_act, Change.symm_act, Change.trans_act,
    rawStep, Change.blocks_act, Change.perm_act]
  simp only [unpack, Equiv.coe_fn_mk, blockDiagonal_apply, Change.blocks_act,
    Prod.mk.injEq, ite_and, Change.iso_apply]

theorem next_good_mem (z : E → Option (Cube I)) (V : Change (I × H) (B × Unit))
    (f : Stage I H) (hf : f ∈ diagAlg (Cube I) V) :
    connect T z f ∈ diagAlg (Cube (Vis I H E)) (liftBasis T z V) := by
  choose d hd using mem_diag.mp hf
  apply mem_diag.mpr
  intro y
  refine ⟨fun p : Full B H E T => d (sample z p.1.2 p.1.1.2 y) p.1.1.1, ?_⟩
  ext ⟨⟨⟨⟨i,w⟩,e⟩,t⟩,u⟩ ⟨⟨⟨⟨j,v⟩,r⟩,s⟩,u'⟩
  rw [lift_apply, ← hd]
  simp only [block_apply, Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

omit [Fintype I] in
theorem pin_unit (a : Mat (I × Unit)) (i j : I) (x y : Unit) :
    pin a (i,x) (j,y) = if i = j then a (i,x) (j,y) else 0 := by
  cases x
  cases y
  by_cases h : i = j
  · subst j; simp [pin, av]
  · simp [pin, block_apply, h]

theorem next_good_expect (z : E → Option (Cube I)) (V : Change (I × H) (B × Unit))
    (f : Stage I H) :
    expectation (liftBasis T z V) (connect T z f) = connect T z (expectation V f) := by
  apply ContinuousMap.ext
  intro y
  apply (show Function.Injective (fun a => (liftBasis T z V).iso a) from
    (liftBasis T z V).iso.injective)
  dsimp only
  rw [expectation_apply]
  ext ⟨⟨⟨⟨i,w⟩,e⟩,t⟩,u⟩ ⟨⟨⟨⟨j,v⟩,r⟩,s⟩,u'⟩
  rw [pin_unit, lift_apply, lift_apply, expectation_apply, pin_unit]
  simp only [Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

theorem next_good_normal (z : E → Option (Cube I)) (V : Change (I × H) (B × Unit))
    (f : Stage I H) (hf : f ∈ monomials (Cube I) V) :
    connect T z f ∈ monomials (Cube (Vis I H E)) (liftBasis T z V) := by
  intro y
  let g (e : E) : Mat ((B × W H) × Unit) := Matrix.of fun p q =>
    if p.1.2 = q.1.2 then V.iso (f (sample z e p.1.2 y)) (p.1.1,p.2) (q.1.1,q.2) else 0
  have hg (e : E) : MonoBlock (g e) :=
    mono_parallel (fun w : W H => V.iso (f (sample z e w y))) (fun _ => hf _)
      _ (fun _ _ _ _ _ _ => rfl)
  let a : Mat (Vis B H E × Unit) := Matrix.of fun p q =>
    if p.1.2 = q.1.2 then g p.1.2 (p.1.1,p.2) (q.1.1,q.2) else 0
  have ha : MonoBlock a := mono_parallel g hg _ (fun _ _ _ _ _ _ => rfl)
  apply mono_parallel (fun _ : T => a) (fun _ => ha)
  rintro ⟨⟨i,w⟩,e⟩ t u ⟨⟨j,v⟩,r⟩ s u'
  rw [lift_apply]
  simp only [a,g,Matrix.of_apply]
  split_ifs <;> first | rfl | tauto

end XLIX
