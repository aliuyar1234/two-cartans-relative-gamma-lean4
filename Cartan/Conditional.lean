import Cartan.Kraus

/-! The two limit expectations are completely positive bimodule maps. -/

noncomputable section
namespace XLIX
open Matrix GroupApproximation GroupApproximation.LIX Filter Topology
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator CStarAlgebra
attribute [local instance] ambientOrder ambientOrdered

theorem KrausForm.bimodule {A : Type} [CStarAlgebra A] {E : A →ₗ[ℂ] A}
    {D : StarSubalgebra ℂ A} (h : KrausForm E D) (a b : A) (ha : a ∈ D) :
    E (a*b) = a * E b ∧ E (b*a) = E b * a := by
  obtain ⟨P,_,K,he,hc⟩ := h
  have hleft (r : P) : star (K r) * a = a * star (K r) := by
    have hm : star a ∈ D := star_mem ha
    simpa only [star_mul, star_star] using congrArg star (hc r _ hm)
  rw [he, he, he, Finset.mul_sum, Finset.sum_mul]
  constructor
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, hleft, mul_assoc a, mul_assoc a]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_assoc _ a, hc r _ ha, ← mul_assoc]

variable {C : Chain tower} {d : Chain.Data C}

theorem extend_bimodule (h : ∀ i, KrausForm (d.E i) (C.D i))
    (E : Ambient →L[ℂ] Ambient) (he : ∀ i a, E (tower.limIota i a) = tower.limIota i (d.E i a))
    (hf : ∀ a ∈ C.alg, E a = a) (a : Ambient) (ha : a ∈ C.alg) (b : Ambient) :
    E (a*b) = a * E b ∧ E (b*a) = E b * a := by
  have hx : ∀ x y, E (E x*y) = E x * E y ∧ E (y*E x) = E y * E x := by
    refine tower.limit_ind₂ (P := fun x y => E (E x*y) = E x * E y ∧ E (y*E x) = E y * E x)
      (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
        (isClosed_eq (by fun_prop) (by fun_prop))) ?_
    intro i x y
    obtain ⟨h₁,h₂⟩ := (h i).bimodule (d.E i x) y (d.into i x)
    simp only [he, ← map_mul, h₁, h₂, and_self]
  simpa only [hf a ha] using hx a b

theorem extend_cp (h : ∀ i, KrausForm (d.E i) (C.D i))
    (E : Ambient →L[ℂ] Ambient) (he : ∀ i a, E (tower.limIota i a) = tower.limIota i (d.E i a))
    (k : ℕ) (u : Fin k × Fin k → Ambient) : 0 ≤ gram E.toLinearMap u := by
  apply finite_stage_density 0 (fun v => 0 ≤ gram E.toLinearMap v)
    (isClosed_Ici.preimage (gram_cont _)) _ u
  intro m _ a
  obtain ⟨P,_,K,hK,_⟩ := h m
  apply gram_pos _ _ (fun r (z : Ambient) => z * tower.limIota m (K r))
  intro i j l
  change E (star (tower.limIota m (a (l,i))) * tower.limIota m (a (l,j))) = _
  rw [← map_star, ← map_mul, he, hK, map_sum]
  simp only [map_mul, map_star, star_mul, mul_assoc]

/-- Renault's four clauses, including explicit complete positivity and
both module identities for the expectation. -/
def Renault {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (D : StarSubalgebra ℂ A) : Prop :=
  IsClosed (D : Set A) ∧
  (∀ a : A, a ∈ D ↔ ∀ d ∈ D, a * d = d * a) ∧
  Dense (Submodule.span ℂ {z | Normalizes D z} : Set A) ∧
  ∃ E : A →CP A, (∀ a, ‖E a‖ ≤ ‖a‖) ∧ (∀ a, E a ∈ D) ∧
    (∀ a ∈ D, E a = a) ∧ (∀ a, E (star a * a) = 0 → a = 0) ∧
    ∀ a ∈ D, ∀ b, E (a*b) = a * E b ∧ E (b*a) = E b * a

theorem renault_of_form (d : Chain.Data C) (h : ∀ i, KrausForm (d.E i) (C.D i)) :
    Renault C.alg := by
  obtain ⟨E,hn,hi,hf,hfaith,he⟩ := d.expectation_stage ambient_simple
  let L := E.mkContinuous 1 (by simpa only [one_mul] using hn)
  have hc := d.cartan ambient_simple
  exact ⟨hc.1, hc.2.1, hc.2.2.1, cp_of_gram E (extend_cp (d := d) h L he),
    hn,hi,hf,hfaith,extend_bimodule (d := d) h L he hf⟩

theorem good_renault : Renault good.alg :=
  renault_of_form good_data fun i => exp_form (levels i).basis

theorem bad_renault : Renault bad.alg :=
  renault_of_form bad_data fun i => exp_form (std (levels i).I (levels i).H)

end XLIX
