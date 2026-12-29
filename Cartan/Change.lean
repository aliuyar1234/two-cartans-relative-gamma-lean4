import Cartan.Definitions
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate
open Matrix

/-! Changes of orthonormal coordinates, also between differently indexed matrices. -/
noncomputable section
namespace XLIX

abbrev Mat (I : Type) := Matrix I I ℂ

structure Change (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] where
  U : Matrix I J ℂ
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1

namespace Change
variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq E]

def perm (e : J ≃ I) : Change I J where
  U := (1 : Mat I).submatrix id e
  left := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  right := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      Matrix.submatrix_mul_equiv, Matrix.one_mul]
    rfl

def refl (I : Type) [Fintype I] [DecidableEq I] : Change I I := perm (Equiv.refl _)

def symm (u : Change I J) : Change J I where
  U := u.Uᴴ
  left := by rw [Matrix.conjTranspose_conjTranspose, u.right]
  right := by rw [Matrix.conjTranspose_conjTranspose, u.left]

def trans (u : Change I J) (v : Change J K) : Change I K where
  U := u.U * v.U
  left := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc u.Uᴴ,
      u.left, Matrix.one_mul, v.left]
  right := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc v.U,
      v.right, Matrix.one_mul, u.right]

def blocks (u : E → Change I J) : Change (I × E) (J × E) where
  U := blockDiagonal (fun e => (u e).U)
  left := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [Change.left]
    exact blockDiagonal_one
  right := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [Change.right]
    exact blockDiagonal_one

def act (u : Change I J) (a : Mat I) : Mat J := u.Uᴴ * a * u.U

@[simp] theorem perm_act (e : J ≃ I) (a : Mat I) (i j : J) :
    (perm e).act a i j = a (e i) (e j) := by
  simp [perm, act, Matrix.mul_apply, Matrix.one_apply, eq_comm]

@[simp] theorem refl_act (a : Mat I) : (refl I).act a = a := by
  ext i j
  simp [refl]

theorem trans_act (u : Change I J) (v : Change J K) (a : Mat I) :
    (u.trans v).act a = v.act (u.act a) := by
  simp only [act, trans, Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp] theorem symm_act (u : Change I J) (a : Mat I) : u.symm.act (u.act a) = a := by
  simp only [act, symm, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.right, Matrix.one_mul,
      Matrix.mul_assoc, u.right, Matrix.mul_one]

@[simp] theorem act_symm (u : Change I J) (a : Mat J) : u.act (u.symm.act a) = a := by
  simp only [act, symm, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.left, Matrix.one_mul,
      Matrix.mul_assoc, u.left, Matrix.mul_one]

theorem blocks_act (u : E → Change I J) (a : E → Mat I) :
    (blocks u).act (blockDiagonal a) = blockDiagonal (fun e => (u e).act (a e)) := by
  simp only [act, blocks, blockDiagonal_conjTranspose, ← blockDiagonal_mul]

def iso (u : Change I J) : Mat I ≃⋆ₐ[ℂ] Mat J where
  toFun := u.act
  invFun := u.symm.act
  left_inv := u.symm_act
  right_inv := u.act_symm
  map_mul' a b := by
    unfold act
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.U, u.right, Matrix.one_mul]
  map_add' a b := by simp only [act, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by
    simp only [act, Matrix.mul_smul, Matrix.smul_mul]
  map_star' a := by simp only [act, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

@[simp] theorem iso_apply (u : Change I J) (a : Mat I) : u.iso a = u.act a := rfl
@[simp] theorem iso_symm_apply (u : Change I J) (a : Mat J) : u.iso.symm a = u.symm.act a := rfl

theorem norm_act (u : Change I J) (a : Mat I) : ‖u.act a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map u.iso u.iso.injective a

theorem trace_act (u : Change I J) (a : Mat I) : (u.act a).trace = a.trace := by
  rw [act, Matrix.trace_mul_comm, ← Matrix.mul_assoc, u.right, Matrix.one_mul]

end Change
end XLIX
