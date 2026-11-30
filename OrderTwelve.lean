import OrderPatterns
import Mathlib.NumberTheory.Real.Irrational

namespace A366410

open Conjectures.PathCosines Conjectures.NeighborSum
noncomputable section

private def modeRoot {m : ℕ} (j : Fin m) : ℂ := root (m+1) ^ (j.val+1)

private theorem primitive_mode {m : ℕ} (j : Fin m) :
    IsPrimitiveRoot (modeRoot j) (modeOrder j) := by
  have h := root_primitive (by omega : 0 < m+1)
  apply IsPrimitiveRoot.iff_orderOf.mpr
  rw [modeRoot, orderOf_pow' _ (by omega), ← h.eq_orderOf]
  rfl

private theorem trace_mode {m : ℕ} (j : Fin m) :
    modeRoot j + (modeRoot j)⁻¹ = (eigenval j : ℂ) := by
  have h := exp_factor j
  push_cast at h
  dsimp [modeRoot]
  linear_combination h

private theorem square_of_order_twelve {m : ℕ} {j : Fin m} (hj : modeOrder j = 12) :
    eigenval j ^ 2 = 3 := by
  let z := modeRoot j
  have hz : IsPrimitiveRoot z 12 := hj ▸ primitive_mode j
  have h6 : z^6 = -1 :=
    (hz.pow_of_dvd (by decide : 6 ≠ 0) (by decide : 6 ∣ 12)).eq_neg_one_of_two_right
  have hn : z^2+1 ≠ 0 := by
    intro h
    have h4 : z^4 = 1 := by linear_combination (z^2-1)*h
    exact (by decide : ¬ (12 ∣ 4)) ((hz.pow_eq_one_iff_dvd 4).mp h4)
  have he : (z^2+1)*(z^4-z^2+1) = 0 := by linear_combination h6
  have hpoly := (mul_eq_zero.mp he).resolve_left hn
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have htrace : (z+z⁻¹)^2 = 3 := by
    field_simp [hz0]
    linear_combination hpoly
  rw [show z+z⁻¹ = (eigenval j : ℂ) from trace_mode j] at htrace
  exact_mod_cast htrace

-- For a root of unity z these polynomials evaluate to z^n + z^(-n).
private def tracePower (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => x * tracePower x (n+1) - tracePower x n

private theorem trace_on_root {x : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hx : (x:ℂ) = z+z⁻¹) : ∀ n : ℕ, (tracePower x n : ℂ) = z^n+(z⁻¹)^n
  | 0 => by norm_num [tracePower]
  | 1 => by simpa [tracePower] using hx
  | n+2 => by
    rw [tracePower, Complex.ofReal_sub, Complex.ofReal_mul,
      trace_on_root hz hx (n+1), trace_on_root hz hx n, hx]
    simp only [pow_succ]
    field_simp [hz]
    ring

private theorem trace_period {m : ℕ} (j : Fin m) :
    tracePower (eigenval j) (2*(m+1)) = 2 := by
  let N := 2*(m+1)
  have h : modeRoot j ^ N = 1 := by
    change (root (m+1) ^ (j.val+1)) ^ (2*(m+1)) = 1
    rw [pow_right_comm, (root_primitive (by omega : 0 < m+1)).pow_eq_one, one_pow]
  have hn : modeRoot j ≠ 0 := by
    unfold modeRoot
    exact pow_ne_zero _ ((root_primitive (by omega : 0 < m+1)).ne_zero (by omega))
  have ht := trace_on_root hn (trace_mode j).symm N
  rw [inv_pow, h] at ht
  norm_num at ht
  exact_mod_cast ht

private theorem trace_growth {x : ℝ} (hx : 2 < x) :
    ∀ n, 2 ≤ tracePower x n ∧ tracePower x n < tracePower x (n+1)
  | 0 => by simpa [tracePower] using hx
  | n+1 => by
    obtain ⟨hlo, hlt⟩ := trace_growth hx n
    refine ⟨le_trans hlo hlt.le, ?_⟩
    rw [show n+1+1 = n+2 by omega, tracePower]
    nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < tracePower x (n+1) by linarith)]

-- Reduce each trace to a+b√3. Replacing √3 by -√3 preserves the recurrence.
private theorem conjugate_traces {s : ℝ} (hs : s^2 = 3) : ∀ n : ℕ, ∃ a b : ℚ,
    tracePower (1-s) n = (a:ℝ)-(b:ℝ)*s ∧ tracePower (1+s) n = (a:ℝ)+(b:ℝ)*s
  | 0 => ⟨2,0,by norm_num [tracePower],by norm_num [tracePower]⟩
  | 1 => ⟨1,1,by simp [tracePower],by simp [tracePower]⟩
  | n+2 => by
    obtain ⟨a,b,ha,hb⟩ := conjugate_traces hs (n+1)
    obtain ⟨c,d,hc,hd⟩ := conjugate_traces hs n
    refine ⟨a+3*b-c,a+b-d,?_,?_⟩
    · rw [tracePower,ha,hc]
      push_cast
      linear_combination (b:ℝ)*hs
    · rw [tracePower,hb,hd]
      push_cast
      linear_combination (b:ℝ)*hs

private theorem no_small_conjugate {m : ℕ} (k : Fin m) {s : ℝ}
    (hs : s^2=3) (hs1 : 1<s) (hk : eigenval k=1-s) : False := by
  have irr : Irrational s := by
    have eq : s = Real.sqrt 3 := by
      have hprod : (s-Real.sqrt 3)*(s+Real.sqrt 3)=0 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · linarith [Real.sqrt_nonneg 3]
    rw [eq]
    simpa using Nat.prime_three.irrational_sqrt
  let N := 2*(m+1)
  obtain ⟨a,b,ha,hb⟩ := conjugate_traces hs N
  have ht : tracePower (1-s) N = 2 := hk ▸ trace_period k
  have hb0 : b = 0 := by
    by_contra h
    have h' : (b:ℝ) ≠ 0 := by exact_mod_cast h
    apply irr
    refine ⟨(a-2)/b, ?_⟩
    push_cast
    apply (div_eq_iff h').mpr
    linarith [ha.symm.trans ht, mul_comm s (b:ℝ)]
  subst b
  simp only [Rat.cast_zero, zero_mul, sub_zero, add_zero] at ha hb
  have eq2 : tracePower (1+s) N = 2 := hb.trans (ha.symm.trans ht)
  obtain ⟨low,lt⟩ := trace_growth (show 2 < 1+s by linarith) (N-1)
  have idx : N-1+1=N := by dsimp [N]; omega
  rw [idx,eq2] at lt
  linarith

/-- A product-two triple of genuine modes cannot contain two orders equal to twelve.
The modes can be permuted since the frequency product is symmetric. -/
theorem no_two_order_twelve {m : ℕ} (i j k : Fin m)
    (hi : modeOrder i=12) (hj : modeOrder j=12) : frequencyProduct (i,j,k) ≠ 2 := by
  intro hit
  let x := eigenval i
  let y := eigenval j
  let t := eigenval k
  have hx : x^2=3 := square_of_order_twelve hi
  have hy : y^2=3 := square_of_order_twelve hj
  change (1+x)*((1+y)*(1+t))=2 at hit
  have hbound : -2<t := by
    have h := Real.strictAntiOn_cos (show theta k ∈ Set.Icc 0 Real.pi from
      ⟨(theta_bounds k).1.le,(theta_bounds k).2.le⟩)
      (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) (theta_bounds k).2
    rw [Real.cos_pi] at h
    dsimp [t,eigenval]
    linarith
  have hub : t ≤ 2 := by dsimp [t,eigenval]; linarith [Real.cos_le_one (theta k)]
  have split : (x-y)*(x+y)=0 := by linear_combination hx-hy
  rcases mul_eq_zero.mp split with h | h
  · have same : y=x := by linarith
    rw [same] at hit
    have ident : (1+x)*((1+x)*(2-x))=2 := by linear_combination (-x)*hx
    have nz : 1+x ≠ 0 := by
      intro he
      have heq : x = -1 := by linarith
      rw [heq] at hx
      norm_num at hx
    have eq : 1+t=2-x := mul_left_cancel₀ nz (mul_left_cancel₀ nz (hit.trans ident.symm))
    have xlo : -1 ≤ x := by linarith
    have hs1 : 1<x := by
      by_contra! hs
      nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr hs)]
    exact no_small_conjugate k hx hs1 (by change t=1-x; linarith)
  · have en : y = -x := by linarith
    rw [en] at hit
    have hneg : (1+x)*(1+ -x) = -2 := by linear_combination -hx
    rw [← mul_assoc,hneg] at hit
    linarith

private theorem half_tag_iff {d : ℕ} : orderTag d = 2 ↔ d = 12 := by
  constructor
  · intro h
    by_contra hn
    unfold orderTag at h
    simp only [if_neg hn] at h
    split_ifs at h <;> norm_num at h
  · rintro rfl
    norm_num [orderTag]

/-- The two remaining necessary patterns, with all permutations included. -/
theorem mode_order_patterns_refined {m : ℕ} (i j k : Fin m)
    (hit : frequencyProduct (i,j,k) = 2) :
    [orderTag (modeOrder i), orderTag (modeOrder j), orderTag (modeOrder k)].Perm [1,0,0] ∨
    [orderTag (modeOrder i), orderTag (modeOrder j), orderTag (modeOrder k)].Perm [2,3,3] := by
  rcases mode_order_patterns i j k hit with h | h | h
  · exact Or.inl h
  · exfalso
    have cnt := h.count_eq 2
    have atLeastTwo :
        (modeOrder i=12 ∧ modeOrder j=12) ∨ (modeOrder i=12 ∧ modeOrder k=12) ∨
        (modeOrder j=12 ∧ modeOrder k=12) := by
      by_cases hi : orderTag (modeOrder i)=2 <;>
        by_cases hj : orderTag (modeOrder j)=2 <;>
        by_cases hk : orderTag (modeOrder k)=2 <;>
        simp_all [← half_tag_iff]
    rcases atLeastTwo with ⟨hi,hj⟩ | ⟨hi,hk⟩ | ⟨hj,hk⟩
    · exact no_two_order_twelve i j k hi hj hit
    · apply no_two_order_twelve i k j hi hk
      simpa [frequencyProduct, mul_comm, mul_left_comm, mul_assoc] using hit
    · apply no_two_order_twelve j k i hj hk
      simpa [frequencyProduct, mul_comm, mul_left_comm, mul_assoc] using hit
  · exact Or.inr h

end
end A366410

#print axioms A366410.no_two_order_twelve
#print axioms A366410.mode_order_patterns_refined
