import Cartan.BadStep

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]

def parallel (σ : J → Equiv.Perm I) : Equiv.Perm (I × J) where
  toFun p := (σ p.2 p.1,p.2)
  invFun q := ((σ q.2).symm q.1,q.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

omit [Fintype I] [Fintype H] in
theorem mono_parallel [DecidableEq J] (f : J → Mat (I × H)) (hf : ∀ j, MonoBlock (f j))
    (g : Mat ((I × J) × H))
    (hg : ∀ i w x j z y, g ((i,w),x) ((j,z),y) =
      if w = z then f w (i,x) (j,y) else 0) : MonoBlock g := by
  choose σ c b χ hc using hf
  refine ⟨parallel σ, fun p => c p.2 p.1, fun p => b p.2 p.1, fun p => χ p.2 p.1, ?_⟩
  rintro ⟨i,w⟩ x ⟨j,z⟩ y
  by_cases hw : w = z
  · subst z; simp [hg, hc, parallel]
  · simp [hg, parallel, hw, Ne.symm hw]

omit [Fintype E] [DecidableEq E] in
theorem branch_mono (z : E → Option (Cube I)) (e : E) (f : Stage I H)
    (hf : ∀ x, MonoBlock (f x)) (y : Cube (Vis I H E)) :
    MonoBlock (branch z e f y) := by
  cases h : z e with
  | none =>
    apply mono_parallel (fun w : W H => f (slice e w y)) (fun _ => hf _)
    intro i w x j w' y'
    exact ordinary z h f y i j w w' x y'
  | some x =>
    rw [point z h]
    exact (hf x).reveal_mem

omit [Fintype I] [Fintype H] [Fintype T] in
theorem mono_augment [AddCommGroup T] {f : Mat (I × H)} (hf : MonoBlock f)
    (g : Mat (I × (H × T)))
    (hg : ∀ i x t j y s, g (i,(x,t)) (j,(y,s)) =
      if t = s then f (i,x) (j,y) else 0) : MonoBlock g := by
  obtain ⟨σ,c,b,χ,h⟩ := hf
  refine ⟨σ,c,fun i => (b i,0), fun i => (χ i).compAddMonoidHom (AddMonoidHom.fst H T), ?_⟩
  rintro i ⟨x,t⟩ j ⟨y,s⟩
  by_cases ht : t = s
  · subst s; simp [hg, h]
  · simp [hg, ht, Ne.symm ht]

theorem next_bad_normal [AddCommGroup T] (z : E → Option (Cube I)) (f : Stage I H)
    (hf : f ∈ monomials (Cube I) (std I H)) :
    connect T z f ∈ monomials (Cube (Vis I H E)) (std (Vis I H E) (H × T)) := by
  have hh (x : Cube I) : MonoBlock (f x) := by
    simpa only [std, Change.iso_apply, Change.refl_act] using hf x
  intro y
  simp only [std, Change.iso_apply, Change.refl_act]
  let g (e : E) : Mat ((I × W H) × (H × T)) :=
    Matrix.of fun r s =>
      if r.2.2 = s.2.2 then branch z e f y (r.1,r.2.1) (s.1,s.2.1) else 0
  have hmono (e : E) : MonoBlock (g e) :=
    mono_augment (branch_mono z e f hh y) _ (fun _ _ _ _ _ _ => rfl)
  apply mono_parallel g hmono
  rintro i e ⟨x,t⟩ j d ⟨b,s⟩
  rw [next_apply]
  simp [g, ite_and]

end XLIX
