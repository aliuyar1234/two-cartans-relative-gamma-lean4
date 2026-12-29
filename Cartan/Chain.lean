import Cartan.Traces

/-! Gluing diagonal pairs. Maximal abelianness is checked in the limit. -/
noncomputable section
open GroupApproximation GroupApproximation.LIX
namespace XLIX

variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] {T : CStarTower A}

structure Chain (T : CStarTower A) where
  D : ∀ i, StarSubalgebra ℂ (A i)
  push : ∀ i x, x ∈ D i → T.succHom i x ∈ D (i+1)

namespace Chain
variable (C : Chain T)

theorem climb_mem {i j : ℕ} (h : i ≤ j) {x : A i} (hx : x ∈ C.D i) :
    T.climb j i x ∈ C.D j := by
  induction j, h using Nat.le_induction with
  | base => rwa [T.climb_self]
  | succ j h ih => rw [T.climb_succ h]; exact C.push _ _ ih

def image (i : ℕ) : StarSubalgebra ℂ T.Limit := StarSubalgebra.map (T.limIota i) (C.D i)

theorem image_mono : Monotone C.image := by
  intro i j h x hx
  obtain ⟨a, ha, rfl⟩ := StarSubalgebra.mem_map.mp hx
  exact StarSubalgebra.mem_map.mpr ⟨T.climb j i a, C.climb_mem h ha, T.limIota_climb h a⟩

def alg : StarSubalgebra ℂ T.Limit := (⨆ i, C.image i).topologicalClosure

theorem closed : IsClosed (C.alg : Set T.Limit) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem mem {i : ℕ} {a : A i} (ha : a ∈ C.D i) : T.limIota i a ∈ C.alg :=
  (StarSubalgebra.le_topologicalClosure _)
    ((le_iSup C.image i) (StarSubalgebra.mem_map.mpr ⟨a, ha, rfl⟩))

theorem carrier : (C.alg : Set T.Limit) = closure (⋃ i, (C.image i : Set T.Limit)) := by
  rw [alg, StarSubalgebra.topologicalClosure_coe,
    StarSubalgebra.coe_iSup_of_directed C.image_mono.directed_le]

theorem ind {P : T.Limit → Prop} (hc : IsClosed {x | P x}) (i : ℕ)
    (hs : ∀ j ≥ i, ∀ x ∈ C.D j, P (T.limIota j x)) {a : T.Limit} (ha : a ∈ C.alg) :
    P a := by
  have h : a ∈ closure (⋃ i, (C.image i : Set T.Limit)) := C.carrier ▸ (show a ∈ (C.alg : Set T.Limit) from ha)
  refine closure_minimal ?_ hc h
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy, rfl⟩ := StarSubalgebra.mem_map.mp (C.image_mono (le_max_left n i) hn)
  exact hs _ (le_max_right n i) y hy

theorem comm (hc : ∀ i, ∀ a ∈ C.D i, ∀ b ∈ C.D i, a * b = b * a)
    {x : T.Limit} (hx : x ∈ C.alg) (y : T.Limit) (hy : y ∈ C.alg) : x * y = y * x := by
  refine C.ind (P := fun z => z * y = y * z)
    (isClosed_eq (by fun_prop) (by fun_prop)) 0 ?_ hx
  intro i _ a ha
  refine C.ind (P := fun z => T.limIota i a * z = z * T.limIota i a)
    (isClosed_eq (by fun_prop) (by fun_prop)) i ?_ hy
  intro j hj b hb
  rw [← T.limIota_climb hj a, ← map_mul, ← map_mul, hc j _ (C.climb_mem hj ha) b hb]

theorem normalizes {i : ℕ} (a : A i)
    (h : ∀ j ≥ i, Normalizes (C.D j) (T.climb j i a)) :
    Normalizes C.alg (T.limIota i a) := by
  intro x hx
  let u := T.limIota i a
  refine C.ind (P := fun z => u * z * star u ∈ C.alg ∧ star u * z * u ∈ C.alg)
    (IsClosed.inter (C.closed.preimage (f := fun z => u * z * star u) (by fun_prop))
      (C.closed.preimage (f := fun z => star u * z * u) (by fun_prop))) i ?_ hx
  intro j hj b hb
  have ht := h j hj b hb
  dsimp only [u]
  rw [← T.limIota_climb hj a, ← map_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact ⟨C.mem ht.1, C.mem ht.2⟩

theorem regular (M : ∀ i, Set (A i))
    (hpush : ∀ i a, a ∈ M i → T.succHom i a ∈ M (i+1))
    (hn : ∀ i a, a ∈ M i → Normalizes (C.D i) a)
    (hspan : ∀ i (a : A i), a ∈ Submodule.span ℂ (M i)) :
    Dense (Submodule.span ℂ {z | Normalizes C.alg z} : Set T.Limit) := by
  let P := Submodule.span ℂ {z | Normalizes C.alg z}
  refine fun x => closure_mono (s := ⋃ i, (T.stage i : Set T.Limit)) ?_ (T.dense_iUnion_stage x)
  intro x hx
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
  change T.limIota i a ∈ P
  have hle : Submodule.span ℂ (M i) ≤ P.comap (T.limIota i).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    change T.limIota i z ∈ P
    refine Submodule.subset_span (C.normalizes z ?_)
    intro j hj
    apply hn
    induction j, hj using Nat.le_induction with
    | base => rwa [T.climb_self]
    | succ j hj ih => rw [T.climb_succ hj]; exact hpush j _ ih
  exact hle (hspan i a)

end Chain
end XLIX
