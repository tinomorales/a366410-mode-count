import OMAStatements.S_oeis_a366410
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Author: NOELOO6. License: Apache-2.0. Original problem by Dutta, Mandal, Gupta and Chatterjee. -/

/-! # Sine eigenvectors of the finite path

The missing left and right neighbours are supplied by the two zero
boundary values of the sine function at integer multiples of π.
-/

namespace Conjectures.PathCosines
open SimpleGraph Matrix Finset Real
noncomputable section
open scoped Matrix

instance pathAdjDecidable (d : ℕ) : DecidableRel (pathGraph d).Adj := fun i j =>
  decidable_of_iff _ pathGraph_adj.symm

def upper (R : Type*) [Zero R] [One R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => if i.val+1=j.val then 1 else 0

theorem adj_split (R : Type*) [Semiring R] (d : ℕ) :
    (pathGraph d).adjMatrix R=upper R d+(upper R d)ᵀ := by
  classical
  ext i j
  simp only [adjMatrix_apply,pathGraph_adj,Matrix.add_apply,transpose_apply,upper]
  split_ifs <;> simp_all <;> omega

def theta {d : ℕ} (j : Fin d) := ((j.val:ℝ)+1)*π/(d+1)
def eigenval {d : ℕ} (j : Fin d) := 2*cos (theta j)
def vec {d : ℕ} (j : Fin d) (i : Fin d) := sin (((i.val:ℝ)+1)*theta j)

theorem theta_bounds {d : ℕ} (j : Fin d) : 0<theta j ∧ theta j<π := by
  have H : (j.val:ℝ)<d := by exact_mod_cast j.isLt
  unfold theta
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr H) Real.pi_pos]

theorem eigenval_inj (d : ℕ) : Function.Injective (@eigenval d) := by
  intro i j eq
  have eq':=Real.strictAntiOn_cos.injOn (show theta i ∈ Set.Icc 0 π from
    ⟨(theta_bounds i).1.le,(theta_bounds i).2.le⟩)
    (show theta j ∈ Set.Icc 0 π from ⟨(theta_bounds j).1.le,(theta_bounds j).2.le⟩)
    (show cos (theta i)=cos (theta j) by unfold eigenval at eq; linarith)
  unfold theta at eq'
  apply Fin.ext
  have h : (i.val:ℝ)+1=(j.val:ℝ)+1 :=
    mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj' (by positivity : (d:ℝ)+1≠0)).mp eq')
  exact_mod_cast add_right_cancel h

theorem sin_right {d : ℕ} (j : Fin d) : sin (((d:ℝ)+1)*theta j)=0 := by
  rw [theta,show ((d:ℝ)+1)*(((j.val:ℝ)+1)*π/(d+1))=(j.val+1:ℕ)*π by
    push_cast; field_simp,Real.sin_nat_mul_pi]

theorem neighbour_right {d : ℕ} (j i : Fin d) :
    (upper ℝ d *ᵥ vec j) i=sin (((i.val:ℝ)+2)*theta j) := by
  classical
  change ∑ k,upper ℝ d i k*vec j k=_
  by_cases h : i.val+1<d
  · let t : Fin d:=⟨i.val+1,h⟩
    rw [sum_eq_single t]
    · simp [upper,t,vec]; congr 2; ring
    · intro k _ ne
      rw [upper,if_neg (fun e => ne (Fin.ext e.symm)),zero_mul]
    · simp
  · have allz : ∀ k : Fin d,upper ℝ d i k=0 := fun k => if_neg (by omega)
    simp only [allz,zero_mul,sum_const_zero]
    have hi : (i.val:ℝ)+2=(d:ℝ)+1 := by exact_mod_cast (show i.val+2=d+1 by omega)
    rw [hi,sin_right]

theorem neighbour_left {d : ℕ} (j i : Fin d) :
    ((upper ℝ d)ᵀ *ᵥ vec j) i=sin ((i.val:ℝ)*theta j) := by
  classical
  change ∑ k,upper ℝ d k i*vec j k=_
  by_cases h : 0 < i.val
  · let t : Fin d:=⟨i.val-1,by omega⟩
    have ht : t.val+1=i.val := by dsimp [t]; omega
    rw [sum_eq_single t]
    · rw [upper,if_pos ht,one_mul,vec]
      congr 2; exact_mod_cast ht
    · intro k _ ne
      rw [upper,if_neg (fun e => ne (Fin.ext (by dsimp [t]; omega))),zero_mul]
    · simp
  · have allz : ∀ k : Fin d,upper ℝ d k i=0 := fun k => if_neg (by omega)
    simp [allz,show i.val=0 by omega]

theorem eigen_eq {d : ℕ} (j : Fin d) :
    (pathGraph d).adjMatrix ℝ *ᵥ vec j=eigenval j • vec j := by
  rw [adj_split,Matrix.add_mulVec]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neighbour_right,neighbour_left,vec,eigenval]
  rw [show ((i.val:ℝ)+2)*theta j=((i.val:ℝ)+1)*theta j+theta j by ring,
    show (i.val:ℝ)*theta j=((i.val:ℝ)+1)*theta j-theta j by ring,Real.sin_add,Real.sin_sub]
  ring

theorem eigen_independent (d : ℕ) : LinearIndependent ℝ (@vec d) := by
  apply Module.End.eigenvectors_linearIndependent' ((pathGraph d).adjMatrix ℝ).mulVecLin _ (eigenval_inj d)
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (eigen_eq j),?_⟩
  intro eq
  let i : Fin d:=⟨0,by have h:=j.isLt; omega⟩
  have h:=congrFun eq i
  have nz:=(Real.sin_pos_of_pos_of_lt_pi (theta_bounds j).1 (theta_bounds j).2).ne'
  exact nz (by simpa [vec,i] using h)

end
end Conjectures.PathCosines
namespace Conjectures.NeighborSum
open Finset Matrix Conjectures.PathCosines
open scoped Kronecker Matrix
noncomputable section

export OMA.S_oeis_a366410 (Close N a)

def J (m : ℕ) := 1 + (SimpleGraph.pathGraph m).adjMatrix ℝ
def basisMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => vec j i
def value {m : ℕ} (j : Fin m) := 1+eigenval j
def cube {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) := A ⊗ₖ (A ⊗ₖ A)

theorem basis_diagonal (m : ℕ) : J m * basisMat m = basisMat m * diagonal (@value m) := by
  classical
  ext i j
  have h:=congrFun (eigen_eq j) i
  rw [show J m = 1+(SimpleGraph.pathGraph m).adjMatrix ℝ from rfl,add_mul,one_mul,
    Matrix.add_apply,Matrix.mul_diagonal]
  change vec j i + _ = vec j i *(1+eigenval j)
  change ((SimpleGraph.pathGraph m).adjMatrix ℝ *ᵥ vec j) i = _ at h
  change vec j i + ((SimpleGraph.pathGraph m).adjMatrix ℝ *ᵥ vec j) i = _
  rw [h]
  change vec j i+eigenval j * vec j i = _
  ring

open Classical in
theorem closed_entry (m : ℕ) (i j : Fin m) : J m i j = if Close i j then 1 else 0 := by
  classical
  by_cases he : i=j
  · subst j
    simp [J,Close,Matrix.one_apply,SimpleGraph.adjMatrix_apply]
  · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    have hh : (SimpleGraph.pathGraph m).Adj i j ↔ Close i j := by
      rw [SimpleGraph.pathGraph_adj]
      unfold Close
      omega
    simp only [J,Matrix.add_apply,Matrix.one_apply,if_neg he,zero_add,SimpleGraph.adjMatrix_apply,hh]

theorem original_cube (m : ℕ) :
    (N m - 1).map (Rat.castHom ℝ) = cube (J m) - diagonal (fun _ => (2:ℝ)) := by
  classical
  ext p q
  have hc : cube (J m) p q =
      (if Close p.1 q.1 then (1 : ℝ) else 0) *
      ((if Close p.2.1 q.2.1 then 1 else 0) * (if Close p.2.2 q.2.2 then 1 else 0)) := by
    change J m p.1 q.1 * (J m p.2.1 q.2.1 * J m p.2.2 q.2.2) = _
    rw [closed_entry, closed_entry, closed_entry]
  rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, hc]
  simp only [map_sub, Matrix.one_apply, N, Matrix.diagonal_apply]
  by_cases he : p=q
  · subst q
    simp [Close] <;> norm_num
  · by_cases h1 : Close p.1 q.1 <;> by_cases h2 : Close p.2.1 q.2.1 <;>
      by_cases h3 : Close p.2.2 q.2.2 <;> simp [he,h1,h2,h3]

theorem cube_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : cube (A*B)=cube A*cube B := by
  simp only [cube,mul_kronecker_mul]

theorem det_cube_ne {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : A.det ≠ 0) :
    (cube A).det ≠ 0 := by
  simp [cube,Matrix.det_kronecker,h]


end
end Conjectures.NeighborSum

namespace Conjectures.NeighborSum
open NumberField IntermediateField Conjectures.PathCosines Complex
open scoped IntermediateField
noncomputable section

def root (m : ℕ) : ℂ := exp (2*Real.pi*I/(2*m : ℕ))

theorem root_primitive {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) (2*m) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem exp_factor {d : ℕ} (j : Fin d) :
    (1:ℂ)+root (d+1)^(j.val+1)+(root (d+1)^(j.val+1))⁻¹ =
      ((1+eigenval j : ℝ):ℂ) := by
  have hd : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hw : root (d+1)^(j.val+1) = exp ((theta j : ℂ)*I) := by
    rw [root,←Complex.exp_nat_mul]
    congr 1
    simp only [theta, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
    field_simp <;> ring
  rw [hw,←Complex.exp_neg,show -((theta j:ℂ)*I)=(-(theta j:ℂ))*I by ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg]
  simp [eigenval,Complex.ofReal_cos]
  <;> ring

end
end Conjectures.NeighborSum
