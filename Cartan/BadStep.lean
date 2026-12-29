import Cartan.Corners

noncomputable section
namespace XLIX
open Matrix
open scoped Matrix ComplexConjugate Classical Matrix.Norms.L2Operator

variable {I H E T B J : Type} [Fintype I] [Fintype H] [Fintype E] [Fintype T]
    [DecidableEq I] [DecidableEq H] [DecidableEq E] [DecidableEq T] [AddCommGroup H]

abbrev std (I H : Type) [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] :=
  Change.refl (I × H)

omit [AddCommGroup H] in
theorem mem_std {f : Stage I H} :
    f ∈ diagAlg (Cube I) (std I H) ↔ ∀ x, ∃ d : I → ℂ, block H d = f x := by
  simp only [mem_diag, std, Change.iso_apply, Change.refl_act]

omit [AddCommGroup H] in
theorem expect_std (f : Stage I H) (x : Cube I) :
    expectation (std I H) f x = pin (f x) := by
  simpa only [std, Change.iso_apply, Change.refl_act] using expectation_apply (std I H) f x

omit [Fintype E] [DecidableEq E] in
theorem branch_diagonal (z : E → Option (Cube I)) (e : E) (f : Stage I H)
    (d : Cube I → I → ℂ) (hd : ∀ x, block H (d x) = f x) (y : Cube (Vis I H E)) :
    branch z e f y = block H (fun p : I × W H => d (sample z e p.2 y) p.1) := by
  cases h : z e with
  | none =>
    ext ⟨⟨i,w⟩,a⟩ ⟨⟨j,w'⟩,b⟩
    rw [ordinary z h, ← hd]
    simp only [block_apply, sample, h, Option.getD_none, Prod.mk.injEq]
    split_ifs <;> first | rfl | tauto
  | some x =>
    rw [point z h, ← hd, reveal_block]
    simp only [sample, h, Option.getD_some]

theorem next_diagonal (z : E → Option (Cube I)) (f : Stage I H)
    (d : Cube I → I → ℂ) (hd : ∀ x, block H (d x) = f x) (y : Cube (Vis I H E)) :
    connect T z f y =
      block (H × T) (fun p : Vis I H E => d (sample z p.2 p.1.2 y) p.1.1) := by
  ext ⟨⟨i,e⟩,⟨a,t⟩⟩ ⟨⟨j,e'⟩,⟨b,t'⟩⟩
  rw [next_apply, branch_diagonal z e f d hd]
  simp only [block_apply, Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

theorem next_bad_mem (z : E → Option (Cube I)) (f : Stage I H)
    (hf : f ∈ diagAlg (Cube I) (std I H)) :
    connect T z f ∈ diagAlg (Cube (Vis I H E)) (std (Vis I H E) (H × T)) := by
  choose d hd using mem_std.mp hf
  exact mem_std.mpr fun y => ⟨_, (next_diagonal z f d hd y).symm⟩

omit [Fintype E] [DecidableEq E] in
theorem branch_av (z : E → Option (Cube I)) (e : E) (f : Stage I H)
    (y : Cube (Vis I H E)) (p : I × W H) :
    av (branch z e f y) p = av (f (sample z e p.2 y)) p.1 := by
  cases h : z e with
  | none =>
    obtain ⟨i,w⟩ := p
    simp only [av, ordinary z h, sample, h, Option.getD_none, ite_true]
  | some x =>
    rw [point z h]
    simp only [av, reveal_self, ite_true, sample, h, Option.getD_some]
    exact av_const _

theorem next_av [Nonempty T] (z : E → Option (Cube I)) (f : Stage I H) (y : Cube (Vis I H E))
    (p : I × W H) (e : E) :
    av (connect T z f y) (p,e) = av (f (sample z e p.2 y)) p.1 := by
  rw [← branch_av z e f y p]
  simp only [av, Fintype.sum_prod_type, next_apply, true_and, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem next_bad_expect [Nonempty T] (z : E → Option (Cube I)) (f : Stage I H) :
    expectation (std (Vis I H E) (H × T)) (connect T z f) =
      connect T z (expectation (std I H) f) := by
  apply ContinuousMap.ext
  intro y
  rw [expect_std, pin, next_diagonal z _ (fun x => av (f x))
    (fun x => (expect_std f x).symm)]
  congr 1
  funext p
  exact next_av z f y p.1 p.2

end XLIX
