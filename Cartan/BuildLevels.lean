import Cartan.Levels

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {n : ℕ}

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 550000 in
theorem extend_level (L : Level n) : ∃ M : Level (n+1), Nonempty (Edge L M) := by
  obtain ⟨F, hF⟩ := net n L.I
  have : Nonempty (↥F) := ⟨(hF default).choose⟩
  let T := ZMod (copies n)
  let E := Edges n (↥F)
  let z : E → Option L.X := labels n (fun i : F => i.val)
  let a : Fin (ordinaryCount n (↥F)) := ⟨0, by unfold ordinaryCount; positivity⟩
  let e : E := Sum.inl a
  have he : z e = none := rfl
  let V := liftBasis T z L.basis
  let M : Level (n+1) :=
    { I := Vis L.I L.H E
      H := L.H × T
      B := Full L.B L.H E T
      di := inferInstanceAs (DecidableEq (Vis L.I L.H E))
      dh := inferInstanceAs (DecidableEq (L.H × T))
      db := @instDecidableEqProd (Vis L.B L.H E) T inferInstance inferInstance
      basis := V
      b := connect T z L.b
      hb := L.hb.step (fun i : F => i.val) }
  let eqT : Fin (copies n) ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  refine ⟨M, ⟨{
    φ := connect (H := L.H) T z
    injective := connect_inj z he
    pb := next_bad_mem z
    pg := next_good_mem z L.basis
    compb := next_bad_expect z
    compg := next_good_expect z L.basis
    monb := next_bad_normal z
    mong := next_good_normal z L.basis
    test := rfl
    divides := next_split eqT z L.basis
    proj := slice (I := L.I) e (0 : W L.H)
    onto := fun x => ⟨duplicate L.H E x, rfl⟩
    metric := ?_
    incl := ordIndex (I := L.I) e (0 : W L.H) (0 : T)
    recover := ordCorner z he (0 : W L.H) (0 : T)
    points := ?_ }⟩⟩
  · intro y w
    rw [Subtype.dist_eq, dist_pi_le_iff dist_nonneg]
    exact fun i => dist_le_pi_dist y.val w.val ((i,(0 : W L.H)),e)
  · intro x
    obtain ⟨j,hj⟩ := hF x
    have hz : z (Sum.inr j) = some j.val := rfl
    exact ⟨j.val, hj, pt_full z hz, fun f => pt_off_le z hz (0 : T) f default⟩

def levels : (n : ℕ) → Level n
  | 0 => first
  | n+1 => (extend_level (levels n)).choose

def link (n : ℕ) : Edge (levels n) (levels (n+1)) :=
  (extend_level (levels n)).choose_spec.some

abbrev system (n : ℕ) := (levels n).A

def tower : CStarTower system where
  succHom n := (link n).φ
  norm_succHom n x := NonUnitalStarAlgHom.norm_map _ (link n).injective x

abbrev Ambient := tower.Limit

def bad : Chain tower where
  D n := (levels n).bad
  push n := (link n).pb

def good : Chain tower where
  D n := (levels n).good
  push n := (link n).pg

theorem bad_not_gamma : ¬ Gamma bad.alg (bad.alg : Set Ambient) := by
  have ho : Obstructs bad.alg (tower.limIota 0 (levels 0).b) :=
    bad.obstruction (fun i => (levels i).b) (fun i => (levels i).hb.diagonal)
      (fun i => (link i).test) (fun i => (levels i).hb.detect)
  exact ho.not_gamma ho.1

theorem good_gamma (S : Set Ambient) : Gamma good.alg S := by
  refine good.gamma ?_ S
  intro k hk N
  obtain ⟨j,hj,he⟩ := copies_often hk N
  refine ⟨j,hj,?_⟩
  rw [← he]
  exact (link j).divides

theorem ambient_separable : TopologicalSpace.SeparableSpace Ambient := by
  have : ∀ n, TopologicalSpace.SeparableSpace (system n) := fun n => (levels n).separable
  exact tower.separableSpace_limit

end XLIX
