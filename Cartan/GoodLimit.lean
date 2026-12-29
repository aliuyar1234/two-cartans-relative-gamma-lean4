import Cartan.Chain

noncomputable section
open GroupApproximation GroupApproximation.LIX
open scoped ComplexOrder
namespace XLIX

section
variable {R S : Type} [CStarAlgebra R] [CStarAlgebra S]

theorem Tracial.pull {τ : S →ₗ[ℂ] ℂ} (ht : Tracial τ) (φ : R →⋆ₐ[ℂ] S) :
    Tracial (τ.comp φ.toLinearMap) := by
  refine ⟨?_, fun x => (ht.2.1 (φ x)).trans (NonUnitalStarAlgHom.norm_apply_le φ x), ?_, ?_⟩
  · change τ (φ 1) = 1
    rw [map_one, ht.1]
  · intro x y
    change τ (φ (x * y)) = τ (φ (y * x))
    rw [map_mul φ, map_mul φ, ht.2.2.1]
  · intro x
    change 0 ≤ τ (φ (star x * x))
    rw [map_mul, map_star]
    exact ht.2.2.2 _

def Split (φ : R →⋆ₐ[ℂ] S) (D : StarSubalgebra ℂ S) (k : ℕ) : Prop :=
  ∃ p : Fin k → S, (∑ i, p i) = 1 ∧ ∀ i,
    p i ∈ D ∧ IsSelfAdjoint (p i) ∧ ‖p i + p i - 1‖ ≤ 1 ∧
    ‖p i‖ ≤ 1 ∧ p i * p i = p i ∧ (∀ a, p i * φ a = φ a * p i) ∧
    ∀ τ : S →ₗ[ℂ] ℂ, Tracial τ → ∀ a, k • τ (φ a * p i) = τ (φ a)

theorem split_estimates (k : ℕ) {τ : R →ₗ[ℂ] ℂ} (ht : Tracial τ)
    {p a x : R} (hp : ‖p‖ ≤ 1) (hc : p * x = x * p) (hτ : k • τ (x * p) = τ x)
    {ε : ℝ} (ha : ‖x - a‖ < min (1/4) (ε / (k + 4))) :
    ‖τ (star (p*a-a*p) * (p*a-a*p))‖ < ε ∧ ‖k • τ (a*p) - τ a‖ < ε := by
  rw [lt_min_iff, norm_sub_rev] at ha
  have he := (lt_div_iff₀ (by positivity : 0 < (k:ℝ) + 4)).mp ha.2
  have hL := (norm_mul_le p (a-x)).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  have hR := (norm_mul_le (a-x) p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)
  have hc' : ‖p*a - a*p‖ ≤ 2 * ‖a-x‖ := by
    have e : p*a - a*p = p*(a-x) - (a-x)*p := by rw [mul_sub, sub_mul, hc]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have h0 := norm_nonneg (a - x)
  constructor
  · apply lt_of_le_of_lt (ht.2.1 _)
    rw [CStarRing.norm_star_mul_self]
    have h1 : ‖p * a - a * p‖ ≤ 1 := by linarith [ha.1]
    have h2 := mul_le_of_le_one_right (norm_nonneg (p * a - a * p)) h1
    nlinarith [show 0 ≤ (k:ℝ) * ‖a-x‖ by positivity]
  · have e : k • τ (a*p) - τ a = k • τ ((a-x)*p) - τ (a-x) := by
      rw [sub_mul, map_sub, map_sub, smul_sub, hτ]
      abel
    rw [e]
    apply lt_of_le_of_lt (norm_sub_le _ _)
    apply lt_of_le_of_lt (add_le_add norm_nsmul_le (ht.2.1 _))
    exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_left ((ht.2.1 _).trans hR) (Nat.cast_nonneg k)) _)
      (by linarith)

end
end XLIX

namespace XLIX.Chain
variable {A : ℕ → Type} [∀ n, CStarAlgebra (A n)] {T : CStarTower A} (C : Chain T)

theorem gamma (h : ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N, Split (T.succHom n) (C.D (n+1)) k)
    (S : Set T.Limit) : Gamma C.alg S := by
  intro k hk F ε hε
  obtain ⟨N, hN⟩ := T.approx_finite F (show (0 : ℝ) < min (1/4) (ε / (k + 4)) by positivity)
  obtain ⟨n, hn, p, hsum, hp⟩ := h k hk N
  let φ := T.limIota (n+1)
  refine ⟨fun i => φ (p i), ?_, ?_⟩
  · intro i
    obtain ⟨hd, hs, hb, _⟩ := hp i
    refine ⟨C.mem hd, hs.map φ, ?_⟩
    rw [← map_add, ← map_one φ, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le φ _).trans hb
  intro τ ht
  constructor
  · rw [← map_sum, hsum, map_one, sub_self, mul_zero, map_zero, norm_zero]
    exact hε
  intro i
  obtain ⟨_, _, _, hb, hi, hc, htr⟩ := hp i
  constructor
  · rw [← map_mul φ, hi, sub_self, map_zero, norm_zero]
    exact hε
  intro a ha
  obtain ⟨x, hx⟩ := hN n hn a ha
  have he : T.limIota n x = φ (T.succHom n x) := (T.limIota_succHom n x).symm
  rw [he] at hx
  have hc' : φ (p i) * φ (T.succHom n x) = φ (T.succHom n x) * φ (p i) := by
    rw [← map_mul, ← map_mul, hc]
  have hτ' : k • τ (φ (T.succHom n x) * φ (p i)) = τ (φ (T.succHom n x)) := by
    rw [← map_mul φ]
    exact htr _ (ht.pull φ) x
  have hh := split_estimates k ht ((NonUnitalStarAlgHom.norm_apply_le φ _).trans hb) hc' hτ' hx
  exact ⟨hh.1, fun _ => hh.2⟩

end XLIX.Chain
