import PathSpectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
The rational nullity in A366410 counts ordered triples in the real sine basis.
The underlying path diagonalization is due to NOELOO6 (upstream PR #116571).
-/

namespace A366410

open Matrix Conjectures.PathCosines Conjectures.NeighborSum
open scoped Matrix Kronecker
noncomputable section

/-- Scalar extension preserves the rank of a rational square matrix. -/
private theorem rank_over_real {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) : (A.map (Rat.castHom ℝ)).rank = A.rank := by
  classical
  let φ := Rat.castHom ℝ
  obtain ⟨l, r, d, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  let L := (l.map Matrix.TransvectionStruct.toMatrix).prod
  let R := (r.map Matrix.TransvectionStruct.toMatrix).prod
  have hL : L.det = 1 := by simp [L]
  have hR : R.det = 1 := by simp [R]
  have cast_det (B : Matrix ι ι ℚ) (hB : B.det = 1) :
      (B.map φ).det ≠ 0 := by
    change (φ.mapMatrix B).det ≠ 0
    rw [← φ.map_det, hB, map_one]
    exact one_ne_zero
  have hA : A = L * diagonal d * R := h
  have hd : φ.mapMatrix (diagonal d) = diagonal (fun i => φ (d i)) := by
    ext i j
    change φ (diagonal d i j) = _
    by_cases e : i = j <;> simp [e]
  have hm : A.map φ = L.map φ * diagonal (fun i => φ (d i)) * R.map φ := by
    change φ.mapMatrix A = φ.mapMatrix L * diagonal (fun i => φ (d i)) * φ.mapMatrix R
    rw [hA, map_mul, map_mul, hd]
  change (A.map φ).rank = A.rank
  rw [hm, rank_mul_eq_left_of_det_ne_zero _ _ (cast_det R hR),
    rank_mul_eq_right_of_det_ne_zero _ _ (cast_det L hL),
    hA, rank_mul_eq_left_of_det_ne_zero _ _ (by simp [hR] : R.det ≠ 0),
    rank_mul_eq_right_of_det_ne_zero _ _ (by simp [hL] : L.det ≠ 0),
    rank_diagonal, rank_diagonal]
  simp [φ]

/-- The modes are indexed from zero in Lean; the sine frequency of i is i.val + 1. -/
def frequencyProduct {m : ℕ} (p : Fin m × Fin m × Fin m) : ℝ :=
  value p.1 * (value p.2.1 * value p.2.2)

/-- Every ordered triple with eigenvalue product two contributes one dimension. -/
theorem dimension_eq_mode_count (n : ℕ) :
    OMA.S_oeis_a366410.a n =
      Nat.card {p : Fin (3*n-1) × Fin (3*n-1) × Fin (3*n-1) // frequencyProduct p = 2} := by
  classical
  let m := 3*n-1
  let I := Fin m × Fin m × Fin m
  let V := cube (basisMat m)
  let f : I → ℝ := frequencyProduct
  let D := diagonal f
  let Q := N m - 1
  let H := Q.map (Rat.castHom ℝ)
  have dV : V.det ≠ 0 := det_cube_ne _ (isUnit_iff_ne_zero.mp <|
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp (eigen_independent m)))
  have e : cube (J m) * V = V * D := by
    change cube (J m) * cube (basisMat m) = cube (basisMat m) * D
    rw [← cube_mul, basis_diagonal, cube_mul]
    congr 1
    simp only [cube, Matrix.diagonal_kronecker_diagonal, D, f] <;> rfl
  have commute : H * V = V * diagonal (fun p => f p - 2) := by
    have hD : diagonal (fun p => f p - 2) = D - diagonal (fun _ => (2 : ℝ)) := by
      ext i j
      by_cases he : i=j <;> simp [D, he]
    rw [hD, Matrix.mul_sub, show H = cube (J m)-diagonal (fun _ => (2:ℝ)) from original_cube m,
      sub_mul, e]
    congr 1
    ext i j
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have hrank := congrArg Matrix.rank commute
  rw [rank_mul_eq_left_of_det_ne_zero _ _ dV, rank_mul_eq_right_of_det_ne_zero _ _ dV,
    rank_diagonal] at hrank
  have castRank : H.rank = Q.rank := rank_over_real Q
  have hsum := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  change Q.rank + Module.finrank ℚ (LinearMap.ker Q.mulVecLin) = _ at hsum
  rw [Module.finrank_pi] at hsum
  change Q.rank + Module.finrank ℚ (LinearMap.ker Q.mulVecLin) = Fintype.card I at hsum
  have hcards := Fintype.card_subtype_compl (fun p : I => f p = 2)
  have hnon : Fintype.card {p : I // f p - 2 ≠ 0} = Fintype.card {p : I // ¬ f p = 2} := by
    simp [sub_eq_zero]
  have rankFormula : Q.rank = Fintype.card I - Fintype.card {p : I // f p = 2} :=
    calc
      Q.rank = H.rank := castRank.symm
      _ = Fintype.card {p : I // f p - 2 ≠ 0} := hrank
      _ = Fintype.card {p : I // ¬ f p = 2} := hnon
      _ = _ := hcards
  rw [rankFormula] at hsum
  change Module.finrank ℚ (LinearMap.ker Q.mulVecLin) = Nat.card {p : I // f p = 2}
  rw [Nat.card_eq_fintype_card]
  have cancel (nullity modes total : ℕ) (le : modes ≤ total)
      (eqn : total - modes + nullity = total) : nullity = modes := by omega
  exact cancel _ _ (Fintype.card I) (Fintype.card_subtype_le _) hsum

end
end A366410

#print axioms A366410.dimension_eq_mode_count
