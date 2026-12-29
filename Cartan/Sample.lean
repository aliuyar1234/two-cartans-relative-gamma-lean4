import Cartan.CP

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

structure Spot (n m : ℕ) where
  y : (levels m).X
  e : (levels n).R ↪ (levels m).R

namespace Spot
variable {n m : ℕ}

def init (x : (levels n).X) : Spot n n := ⟨x, Function.Embedding.refl _⟩

def advance (q : Spot n m) : Spot n (m+1) :=
  ⟨((link m).onto q.y).choose, q.e.trans (link m).incl⟩

def atLevel (x : (levels n).X) (h : n ≤ m) : Spot n m :=
  Nat.leRecOn (motive := Spot n) h advance (init x)

def cut (q : Spot n m) : system m →ₗ[ℂ] Mat (levels n).R where
  toFun a := (a q.y).submatrix q.e q.e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem advance_cut (q : Spot n m) (a : system m) :
    q.advance.cut (tower.succHom m a) = q.cut a := by
  let z := ((link m).onto q.y).choose
  change (((link m).φ a z).submatrix (link m).incl (link m).incl).submatrix q.e q.e =
    (a q.y).submatrix q.e q.e
  rw [(link m).recover, show (link m).proj z = q.y from ((link m).onto q.y).choose_spec]

theorem cut_le (q : Spot n m) (a : system m) : ‖q.cut a‖ ≤ ‖a‖ :=
  (sub_bound q.e (a q.y)).trans (a.norm_coe_le_norm _)

def sampleMap (x : (levels n).X) (m : ℕ) : system m →ₗ[ℂ] Mat (levels n).R :=
  if h : n ≤ m then (atLevel x h).cut else
    (evalAt x).toLinearMap.comp (tower.climbHom (le_of_not_ge h)).toLinearMap

theorem sample_above (x : (levels n).X) (h : n ≤ m) :
    sampleMap x m = (atLevel x h).cut := by
  rw [sampleMap, dite_eq_left h]

theorem sample_below (x : (levels n).X) (h : m ≤ n) (a : system m) :
    sampleMap x m a = tower.climb n m a x := by
  rcases h.eq_or_lt with he|hl
  · subst m
    rw [sample_above x le_rfl, atLevel, Nat.leRecOn_self, tower.climb_self]
    rfl
  · rw [sampleMap, dite_eq_right (not_le.mpr hl)]
    rfl

theorem sample_le (x : (levels n).X) (m : ℕ) (a : system m) :
    ‖sampleMap x m a‖ ≤ ‖a‖ := by
  rcases le_total n m with h|h
  · rw [sample_above x h]
    exact cut_le _ _
  · rw [sample_below x h]
    exact ((tower.climb n m a).norm_coe_le_norm _).trans_eq (tower.climb_norm h _)

theorem sample_compat (x : (levels n).X) (m : ℕ) (a : system m) :
    sampleMap x (m+1) (tower.succHom m a) = sampleMap x m a := by
  by_cases h : n ≤ m
  · rw [sample_above x (Nat.le_succ_of_le h), sample_above x h, atLevel, Nat.leRecOn_succ h]
    exact advance_cut _ _
  · rw [sample_below x (by omega), sample_below x (by omega), ← tower.climb_succ_self,
      tower.climb_trans (Nat.le_succ m) (by omega)]

def value (x : (levels n).X) : Ambient →L[ℂ] Mat (levels n).R :=
  (tower.extend_linear (sampleMap x) (sample_le x) (sample_compat x)).choose

theorem value_norm (x : (levels n).X) (a : Ambient) : ‖value x a‖ ≤ ‖a‖ :=
  (tower.extend_linear (sampleMap x) (sample_le x) (sample_compat x)).choose_spec.1 a

theorem value_formula (x : (levels n).X) (m : ℕ) (a : system m) :
    value x (tower.limIota m a) = sampleMap x m a :=
  (tower.extend_linear (sampleMap x) (sample_le x) (sample_compat x)).choose_spec.2 m a

theorem value_self (x : (levels n).X) (a : system n) : value x (tower.limIota n a) = a x := by
  rw [value_formula, sample_below x le_rfl, tower.climb_self]

end Spot
end XLIX
