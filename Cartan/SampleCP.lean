import Cartan.Sample

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra

section
variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] [Nonempty I]

def stripRow (e : I ↪ R) (t : R) (a : Mat R) : Mat I :=
  Matrix.of fun i j => if i = Classical.arbitrary I then a t (e j) else 0

omit [DecidableEq R] in
theorem strip_gram (e : I ↪ R) (a b : Mat R) :
    (star a * b).submatrix e e = ∑ t, star (stripRow e t a) * stripRow e t b := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.star_apply, stripRow, apply_ite]

end

variable {n : ℕ} {J : Type} [Fintype J]

abbrev Values (n : ℕ) (J : Type) := J → Mat (levels n).R

def takeSamples (x : J → (levels n).X) : Ambient →L[ℂ] Values n J :=
  ContinuousLinearMap.pi (fun j => Spot.value (x j))

theorem takeSamples_norm (x : J → (levels n).X) (a : Ambient) : ‖takeSamples x a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => Spot.value_norm (x j) a

omit [Fintype J] in
theorem takeSamples_at (x : J → (levels n).X) (a : system n) :
    takeSamples x (tower.limIota n a) = fun j => a (x j) :=
  funext fun j => Spot.value_self (x j) a

variable [PartialOrder (Values n J)] [StarOrderedRing (Values n J)]

theorem samples_positive (x : J → (levels n).X) (k : ℕ)
    (u : Fin k × Fin k → Ambient) : 0 ≤ gram (takeSamples x).toLinearMap u := by
  apply finite_stage_density n (fun v => 0 ≤ gram (takeSamples x).toLinearMap v)
    (isClosed_Ici.preimage (gram_cont _)) _ u
  intro m hm a
  let q (j : J) := Spot.atLevel (x j) hm
  let f (t : (levels m).R) (c : Ambient) (j : J) :=
    stripRow (q j).e t (Function.invFun (tower.limIota m) c (q j).y)
  apply gram_pos _ _ f
  intro i j l
  funext s
  rw [← map_star (tower.limIota m), ← map_mul (tower.limIota m), Finset.sum_apply]
  change Spot.value (x s) (tower.limIota m (star (a (l,i)) * a (l,j))) = _
  rw [Spot.value_formula, Spot.sample_above (x s) hm]
  have hi (r : system m) : Function.invFun (tower.limIota m) (tower.limIota m r) = r :=
    Function.leftInverse_invFun (tower.limIota_injective m) r
  simp only [f, hi, Pi.mul_apply, Pi.star_apply]
  exact strip_gram (q s).e (a (l,i) (q s).y) (a (l,j) (q s).y)

local instance ambientOrder : PartialOrder Ambient := CStarAlgebra.spectralOrder Ambient
local instance ambientOrdered : StarOrderedRing Ambient := CStarAlgebra.spectralOrderedRing Ambient

def down (x : J → (levels n).X) : Ambient →CP Values n J :=
  cp_of_gram (takeSamples x).toLinearMap (samples_positive x)

end XLIX
