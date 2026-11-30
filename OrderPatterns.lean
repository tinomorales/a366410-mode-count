import ModeCount
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace A366410
open Algebra Polynomial Module IntermediateField
open scoped IntermediateField
noncomputable section
open Classical

private def weight {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] (x : K) : ℚ :=
  (padicValRat 2 (Algebra.norm ℚ x) : ℚ) / finrank ℚ K

private theorem weight_mul {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight (x*y) = weight x + weight y := by
  simp only [weight, map_mul, padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr hy), Int.cast_add, add_div]

private theorem weight_pow {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] (x : K) (n : ℕ) :
    weight (x^n) = n * weight x := by
  simp only [weight, map_pow, padicValRat.pow, Int.cast_mul, Int.cast_natCast]
  ring

private theorem weight_cast {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] (x : ℚ) :
    weight (algebraMap ℚ K x) = padicValRat 2 x := by
  have h : (finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  simp only [weight, Algebra.norm_algebraMap, padicValRat.pow, Int.cast_mul, Int.cast_natCast]
  field_simp

private theorem weight_tower {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (F : IntermediateField ℚ K) (x : F) :
    weight (algebraMap F K x) = weight x := by
  have h : Algebra.norm ℚ (algebraMap F K x) = (Algebra.norm ℚ x) ^ finrank F K := by
    rw [← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow]
  have hF : (finrank F K : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := F) (M := K)).ne'
  have hQ : (finrank ℚ F : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  simp only [weight, h, padicValRat.pow, Int.cast_mul, Int.cast_natCast,
    ← Module.finrank_mul_finrank ℚ F K, Nat.cast_mul]
  field_simp

private def mass (d : ℕ) : ℚ :=
  (padicValRat 2 (((cyclotomic d ℤ).eval 1 : ℤ) : ℚ) : ℚ) / d.totient

private theorem two_val : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide : 1 < 2)

private theorem mass_two_pow (r : ℕ) : mass (2^(r+1)) = 1/(2:ℚ)^r := by
  simp [mass, Polynomial.eval_one_cyclotomic_prime_pow, Nat.totient_prime_pow_succ Nat.prime_two,
    two_val]

private theorem mass_other {d : ℕ} (hd : 1 < d) (hn : ∀ r : ℕ, d ≠ 2^(r+1)) : mass d = 0 := by
  by_cases h : ∃ p k : ℕ, p.Prime ∧ p^k=d
  · obtain ⟨p,k,hp,rfl⟩ := h
    cases k with
    | zero => simp at hd
    | succ k =>
      haveI : Fact p.Prime := ⟨hp⟩
      have hne : 2 ≠ p := by rintro rfl; exact hn k rfl
      simp [mass, padicValRat.of_nat, padicValNat_primes hne]
  · have h' : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p^k ≠ d := fun hp k he => h ⟨_,k,hp,he⟩
    simp [mass, eval_one_cyclotomic_not_prime_pow h']

private theorem weight_sub_one {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    {d : ℕ} {z : K} (hz : IsPrimitiveRoot z d) (hd : 1 < d) :
    weight (z-1) = mass d := by
  by_cases h2 : d = 2
  · subst d
    rw [hz.eq_neg_one_of_two_right]
    have he : (-1:K)-1 = algebraMap ℚ K (-2) := by norm_num
    rw [he,weight_cast, padicValRat.neg, two_val]
    simpa using (mass_two_pow 0).symm
  letI : NeZero d := ⟨by omega⟩
  let F := ℚ⟮z⟯
  let y : F := ⟨z, mem_adjoin_simple_self ℚ z⟩
  letI : IsCyclotomicExtension {d} ℚ F := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hy : IsPrimitiveRoot y d :=
    (show IsPrimitiveRoot (F.subtype y) d from hz).of_map_of_injective (fun _ _ he => Subtype.ext he)
  change weight (algebraMap F K (y-1)) = _
  rw [weight_tower]
  simp only [weight, hy.sub_one_norm_eq_eval_cyclotomic (by omega) (cyclotomic.irreducible_rat (by omega)),
    IsCyclotomicExtension.Rat.finrank d F, mass]

private def factor {K : Type} [Field K] (z : K) := 1+z+z⁻¹

private theorem factor_weight {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] {z : K} {d : ℕ}
    (hz : IsPrimitiveRoot z d) (hd : 2 < d) (hf : factor z ≠ 0) :
    weight (factor z) = if 3 ∣ d then mass (d/3) else 0 := by
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have h1 := sub_ne_zero.mpr (hz.ne_one (by omega))
  have ident : factor z * z * (z-1) = z^3-1 := by
    unfold factor
    field_simp <;> ring
  have h3 : z^3 - 1 ≠ 0 := by rw [← ident]; exact mul_ne_zero (mul_ne_zero hf hz0) h1
  have hw0 : weight z = 0 := by
    have h := weight_pow z d
    rw [hz.pow_eq_one] at h
    have hone : weight (1:K) = 0 := by simp [weight]
    rw [hone] at h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact False.elim ((by exact_mod_cast (show d ≠ 0 by omega) : (d:ℚ) ≠ 0) h')
    · exact h'
  have eqn := congrArg weight ident
  rw [weight_mul (mul_ne_zero hf hz0) h1,weight_mul hf hz0,hw0,add_zero,weight_sub_one hz (by omega)] at eqn
  split_ifs with h
  · have hprim := hz.pow_of_dvd (by decide : (3:ℕ) ≠ 0) h
    have he : 1 < d/3 := by
      have hne : d/3 ≠ 1 := by
        intro hh
        have hh' := hprim.pow_eq_one
        rw [hh, pow_one] at hh'
        exact h3 (sub_eq_zero.mpr hh')
      omega
    have hnot : ∀ r : ℕ, d ≠ 2^(r+1) := by
      intro r eq
      rw [eq] at h
      exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    rw [mass_other (by omega) hnot, add_zero, weight_sub_one hprim he] at eqn
    exact eqn
  · have hprim := hz.pow_of_prime (p := 3) Nat.prime_three h
    rw [weight_sub_one hprim (by omega)] at eqn
    linarith

/-- 0 for a unit at two, 1/2/3 for orders 6/12/24, and 4 for the higher dyadic cases. -/
def orderTag (d : ℕ) : ℕ := if d=6 then 1 else if d=12 then 2 else if d=24 then 3
  else if ∃ r : ℕ, d=3*2^(r+1) then 4 else 0

private inductive Bucket : ℕ → ℚ → Prop where
  | unit : Bucket 0 0
  | full : Bucket 1 1
  | half : Bucket 2 (1/2)
  | quarter : Bucket 3 (1/4)
  | tiny {u} : 0 < u → u ≤ 1/8 → Bucket 4 u

private theorem bucket_of_root {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] {z : K} {d : ℕ}
    (hz : IsPrimitiveRoot z d) (hd : 2 < d) (hf : factor z ≠ 0) :
    Bucket (orderTag d) (weight (factor z)) := by
  rw [factor_weight hz hd hf]
  by_cases ht : ∃ r : ℕ, d=3*2^(r+1)
  · obtain ⟨r,rfl⟩ := ht
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by decide : 0 < 3), mass_two_pow]
    rcases r with _|r
    · norm_num [orderTag]; exact Bucket.full
    rcases r with _|r
    · norm_num [orderTag]; exact Bucket.half
    rcases r with _|r
    · norm_num [orderTag]; exact Bucket.quarter
    have big : 8 ≤ 2^(r+3) := by have := Nat.one_le_two_pow (n := r); rw [pow_add]; omega
    have large : 24 < 3*2^(r+3+1) := by rw [pow_succ]; omega
    rw [orderTag, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨r+3,rfl⟩]
    apply Bucket.tiny (by positivity)
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast big
  · have ne6 : d ≠ 6 := fun h => ht ⟨0,by omega⟩
    have ne12 : d ≠ 12 := fun h => ht ⟨1,by omega⟩
    have ne24 : d ≠ 24 := fun h => ht ⟨2,by omega⟩
    rw [orderTag, if_neg ne6, if_neg ne12, if_neg ne24, if_neg ht]
    split_ifs with h
    · have he : 1 < d/3 := by
        have hne : d ≠ 3 := by
          rintro rfl
          have t := hz.pow_eq_one
          have hx : z ≠ 0 := hz.ne_zero (by decide)
          have h1 := hz.ne_one (by decide)
          have e : factor z * (z*(z-1)) = 0 := by
            calc
              _ = z^3-1 := by unfold factor; field_simp <;> ring
              _ = 0 := by rw [t]; ring
          exact hf ((mul_eq_zero.mp e).resolve_right (mul_ne_zero hx (sub_ne_zero.mpr h1)))
        omega
      rw [mass_other he (fun r e => ht ⟨r,by omega⟩)]
      exact Bucket.unit
    · exact Bucket.unit

/-- Permutations of the three admissible (2-adic) order-tag patterns. -/
def Allowed (i j k : ℕ) : Prop :=
  [i,j,k].Perm [1,0,0] ∨ [i,j,k].Perm [2,2,0] ∨ [i,j,k].Perm [2,3,3]

set_option maxHeartbeats 4000000 in
private theorem buckets_sum {i j k : ℕ} {x y z : ℚ} (a : Bucket i x) (b : Bucket j y)
    (c : Bucket k z) (h : x+y+z=1) : Allowed i j k := by
  cases a <;> cases b <;> cases c <;>
    first | (unfold Allowed; decide) | (exfalso; linarith)

/-- The order of the root of unity for an actual zero-based path mode. -/
def modeOrder {m : ℕ} (j : Fin m) : ℕ :=
  (2*(m+1)) / Nat.gcd (2*(m+1)) (j.val+1)

open Conjectures.NeighborSum in
theorem mode_order_patterns {m : ℕ} (i j k : Fin m)
    (hit : frequencyProduct (i,j,k) = 2) :
    Allowed (orderTag (modeOrder i)) (orderTag (modeOrder j)) (orderTag (modeOrder k)) := by
  let t := root (m+1)
  have ht : IsPrimitiveRoot t (2*(m+1)) := root_primitive (by omega)
  have hi : IsIntegral ℚ t := IsIntegral.of_pow (n := 2*(m+1)) (by omega)
    (by rw [ht.pow_eq_one]; exact isIntegral_one)
  let K := ℚ⟮t⟯
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let a : K := ⟨t,mem_adjoin_simple_self ℚ t⟩
  have ha : IsPrimitiveRoot a (2*(m+1)) :=
    (show IsPrimitiveRoot (K.subtype a) _ from ht).of_map_of_injective (fun _ _ he => Subtype.ext he)
  let z (s : Fin m) := a^(s.val+1)
  have hp (s : Fin m) : IsPrimitiveRoot (z s) (modeOrder s) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [show z s = a^(s.val+1) from rfl, orderOf_pow' _ (by omega), ← ha.eq_orderOf]
    rfl
  have hd (s : Fin m) : 2 < modeOrder s := by
    let d := modeOrder s
    have hpos : 0 < d := by
      have hpow : (z s)^(2*(m+1))=1 := by
        dsimp [z]; rw [pow_right_comm, ha.pow_eq_one, one_pow]
      have hh := orderOf_dvd_of_pow_eq_one hpow
      rw [← (hp s).eq_orderOf] at hh
      exact Nat.pos_of_dvd_of_pos hh (by omega)
    by_contra! hs
    have pow2 : (z s)^2=1 := by
      apply ((hp s).pow_eq_one_iff_dvd 2).mpr
      change d ∣ 2
      change d ≤ 2 at hs
      rcases (show d = 1 ∨ d = 2 by omega) with h | h <;> rw [h] <;> decide
    change (a^(s.val+1))^2=1 at pow2
    rw [← pow_mul, ha.pow_eq_one_iff_dvd] at pow2
    have := Nat.le_of_dvd (by omega : 0 < (s.val+1)*2) pow2
    have := s.isLt
    omega
  have hv (s : Fin m) : algebraMap K ℂ (factor (z s)) = (value s : ℂ) := by
    change (1:ℂ) + t^(s.val+1) + (t^(s.val+1))⁻¹ = ((1+Conjectures.PathCosines.eigenval s : ℝ):ℂ)
    exact exp_factor s
  have prodEq : factor (z i) * (factor (z j) * factor (z k)) = 2 := by
    apply (algebraMap K ℂ).injective
    simp only [map_mul, hv, map_ofNat]
    change value i * (value j * value k) = 2 at hit
    exact_mod_cast hit
  have hne : (2 : K) ≠ 0 := by norm_num
  have hprod := prodEq.trans_ne hne
  have ai := left_ne_zero_of_mul hprod
  have bc := right_ne_zero_of_mul hprod
  have aj := left_ne_zero_of_mul bc
  have ak := right_ne_zero_of_mul bc
  apply buckets_sum (bucket_of_root (hp i) (hd i) ai) (bucket_of_root (hp j) (hd j) aj)
    (bucket_of_root (hp k) (hd k) ak)
  have h2 : weight (2:K) = 1 := by
    simpa only [map_ofNat, two_val, Int.cast_one] using (weight_cast (K := K) 2)
  have eqn := congrArg weight prodEq
  rw [weight_mul ai bc, weight_mul aj ak, h2] at eqn
  linarith

end
end A366410

#print axioms A366410.mode_order_patterns
