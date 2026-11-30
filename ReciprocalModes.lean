import OrderTwelve

/-!
The number-field bounds and the cyclotomic realization below are adapted from
NOELOO6, upstream PR #116571, revision 4dd0a70 (Apache-2.0).
We use them to classify the mode indices, including both converse implications.
-/
namespace Conjectures.NeighborSum
open Finset
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

def factor (z : Rˣ) : R := 1 + (z : R) + (↑z⁻¹ : R)

end Conjectures.NeighborSum

namespace Conjectures.NeighborSum
open NumberField Complex
open scoped ComplexConjugate

theorem real_factor {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* ℂ) (hf : Function.Injective f) {m : ℕ} (hm : 0 < m)
    (z : Rˣ) (hz : (z:R)^m=1) (hn : (z:R)^2≠1) :
    ∃ a : ℝ, f (factor z) = (a:ℂ) ∧ -1 < a ∧ a ≤ 3 := by
  let x := f (z:R)
  have hx : x^m=1 := by dsimp [x]; rw [←map_pow,hz,map_one]
  have hnorm : ‖x‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp (by
    rw [←norm_pow,hx,norm_one])
  have hi : f (↑z⁻¹:R)=x⁻¹ := by
    have h := congrArg f (Units.mul_inv z)
    have hx0 : x≠0 := fun e => z.ne_zero (hf (e.trans f.map_zero.symm))
    apply (mul_left_cancel₀ hx0)
    simpa [x,hx0] using h
  have hval : f (factor z) = ((1+2*x.re : ℝ):ℂ) := by
    simp only [factor,map_add,map_one,hi,Complex.inv_eq_conj hnorm]
    change 1 + x + conj x = _
    apply Complex.ext <;> simp <;> ring
  have hb := Complex.abs_re_le_norm x
  rw [hnorm,abs_le] at hb
  refine ⟨_, hval, ?_, by linarith [hb.2]⟩
  by_contra! h
  have ha : 1+2*x.re = -1 := by linarith [hb.1]
  have hfac : f (factor z) = -1 := by rw [hval,ha]; norm_num
  have hmz : factor z * (z:R) = (z:R)^2+(z:R)+1 := by
    simp only [factor,add_mul,one_mul,Units.inv_mul]; ring
  have hfz : factor z = -1 := hf (by simpa using hfac)
  rw [hfz] at hmz
  have ht : ((z:R)+1)^2=0 := by linear_combination -hmz
  have he : (z:R)+1=0 := eq_zero_of_pow_eq_zero ht
  apply hn
  rw [eq_neg_of_add_eq_zero_left he]
  norm_num

theorem small_house {K : Type*} [Field K] [NumberField K]
    (a b : 𝓞 K) (hab : a*b=1)
    (ha : ∀ σ : K →+* ℂ, ∃ x : ℝ, σ (a:K) = (x:ℂ) ∧ -1 < x ∧ x ≤ 3)
    (hb : ∀ σ : K →+* ℂ, ∃ x : ℝ, σ (b:K) = (x:ℂ) ∧ -1 < x ∧ x ≤ 3) :
    a=1 ∨ a^2-3*a+1=0 := by
  let w := a+b-2
  have hz : w*(w-1)=0 := by
    by_contra hn
    obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm (K:=K) hn
    obtain ⟨x,hx,hxl,hxu⟩ := ha σ
    obtain ⟨y,hy,hyl,hyu⟩ := hb σ
    have he : (x:ℂ)*(y:ℂ)=1 := by
      have hk : (a:K)*(b:K)=1 := by exact_mod_cast hab
      rw [←hx,←hy,←map_mul,hk,map_one]
    have hxy : x*y=1 := by exact_mod_cast he
    have xpos : 0<x := by
      by_contra! h
      have hyneg : y < 0 := by by_contra! h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg h h']
      nlinarith [mul_pos (by linarith : 0<x+1) (by linarith : 0< -y),hyl]
    have ypos : 0<y := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos xpos.le h]
    let t := x+y-2
    have hlow : 0 ≤ t := by
      dsimp [t]; by_contra! h
      nlinarith [sq_nonneg (x-y), mul_pos (by linarith : 0<2-x-y) (by linarith : 0<2+x+y)]
    have hhigh : t ≤ 4/3 := by
      dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hyu)]
    have hsmall : |t*(t-1)| < 1 := by
      rw [abs_lt]; constructor
      · nlinarith [sq_nonneg (t-1/2)]
      · nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)]
    have hval : σ ((w*(w-1):𝓞 K):K) = ((t*(t-1):ℝ):ℂ) := by
      have ht : σ ((algebraMap (𝓞 K) K) (2:𝓞 K)) = 2 := by change σ (2:K)=2; exact map_ofNat _ _
      simp [w,t,hx,hy,ht] <;> push_cast <;> ring
    rw [hval,Complex.norm_real,Real.norm_eq_abs] at hσ
    exact hsmall.not_ge hσ
  rcases mul_eq_zero.mp hz with h|h
  · left
    have h2 : (a-1)^2=0 := by
      dsimp [w] at h
      linear_combination a*h - hab
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
  · right
    dsimp [w] at h
    linear_combination a*h - hab

end Conjectures.NeighborSum


namespace A366410
open Conjectures.PathCosines Conjectures.NeighborSum NumberField IntermediateField
open scoped IntermediateField
noncomputable section

private theorem reciprocal_polynomial {d : ℕ} (i j : Fin d) (hit : value i * value j = 1) :
    value i = 1 ∨ value i ^ 2 - 3 * value i + 1 = 0 := by
  let m:=d+1
  have hm : 0 < m := by dsimp [m]; omega
  have hp:=root_primitive hm
  have hi : IsIntegral ℚ (root m) := IsIntegral.of_pow (n:=2*m) (by omega)
    (by rw [hp.pow_eq_one]; exact isIntegral_one)
  let K := ℚ⟮root m⟯
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField K := {}
  let ω : K := ⟨root m,IntermediateField.mem_adjoin_simple_self ℚ (root m)⟩
  have hw : ω^(2*m) = 1 := by apply Subtype.ext; exact hp.pow_eq_one
  let A : 𝓞 K := ⟨ω,IsIntegral.of_pow (n:=2*m) (by omega) (by rw [hw]; exact isIntegral_one)⟩
  have hA : A^(2*m)=1 := by apply Subtype.ext; exact hw
  let U := Units.mkOfMulEqOne A (A^(2*m-1)) (by
    rw [←pow_succ', Nat.sub_add_cancel (by omega : 1≤2*m), hA])
  let φ : 𝓞 K →+* ℂ := K.subtype.comp (algebraMap (𝓞 K) K)
  have hinj : Function.Injective φ := fun a b e => Subtype.ext (Subtype.ext e)
  have hφ : φ (U:𝓞 K) = root m := rfl
  let z (r : Fin d) := U^(r.val+1)
  have hpz (r : Fin d) : φ (z r:𝓞 K)=root m^(r.val+1) := by simp [z,hφ]
  have hord (r : Fin d) : (z r:𝓞 K)^(2*m)=1 := by
    apply hinj
    rw [map_pow,hpz,pow_right_comm,hp.pow_eq_one,one_pow,map_one]
  have hneq (r : Fin d) : (z r:𝓞 K)^2≠1 := by
    intro h
    have he:=congrArg φ h
    rw [map_pow,hpz,←pow_mul,map_one,hp.pow_eq_one_iff_dvd] at he
    have hv := Nat.le_of_dvd (by omega : 0<(r.val+1)*2) he
    have hr:=r.isLt
    dsimp [m] at hv
    omega
  have hf (r : Fin d) : φ (factor (z r)) = ((1+eigenval r : ℝ):ℂ) := by
    have e : φ (↑(z r)⁻¹:𝓞 K) = (φ (z r:𝓞 K))⁻¹ := by
      have hmul : φ (z r:𝓞 K) * φ (↑(z r)⁻¹:𝓞 K) = 1 := by rw [←map_mul,Units.mul_inv,map_one]
      have hn : φ (z r:𝓞 K) ≠ 0 := fun h => (z r).ne_zero (hinj (h.trans φ.map_zero.symm))
      apply mul_left_cancel₀ hn
      simpa [hn] using hmul
    rw [factor,map_add,map_add,map_one,e,hpz]
    exact exp_factor r
  have prod1 : factor (z i) * factor (z j) = 1 := by
    apply hinj
    rw [map_mul,hf,hf,map_one]
    exact_mod_cast hit
  have bound (r : Fin d) (σ : K →+* ℂ) :=
    real_factor (σ.comp (algebraMap (𝓞 K) K))
      (σ.injective.comp (FaithfulSMul.algebraMap_injective _ _))
      (by omega : 0 < 2*m) (z r) (hord r) (hneq r)
  rcases small_house _ _ prod1 (bound i) (bound j) with h | h
  · left
    have e := congrArg φ h
    rw [hf,map_one] at e
    exact_mod_cast e
  · right
    have e := congrArg φ h
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_zero,map_one,hf] at e
    exact_mod_cast e

/-- The one-based frequency index is p/q of the path denominator. -/
def AtFraction {m : ℕ} (j : Fin m) (p q : ℕ) : Prop := q*(j.val+1)=p*(m+1)

private theorem atFraction_iff {m p q : ℕ} (j : Fin m) (hq : 0 < q) (hpq : p ≤ q) :
    AtFraction j p q ↔ value j = 1 + 2 * Real.cos ((p:ℝ)*Real.pi/q) := by
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have pq : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have realangle : (p:ℝ)*Real.pi/q ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · apply (div_le_iff₀ qpos).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr pq) Real.pi_pos.le]
  have mpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  have angle : AtFraction j p q ↔ theta j = (p:ℝ)*Real.pi/q := by
    unfold AtFraction theta
    constructor
    · intro h
      have h' : (q:ℝ)*((j.val:ℝ)+1)=(p:ℝ)*((m:ℝ)+1) := by exact_mod_cast h
      field_simp
      linear_combination h'
    · intro h
      field_simp at h
      have e : (q:ℝ)*((j.val:ℝ)+1)=(p:ℝ)*((m:ℝ)+1) := by linear_combination h
      exact_mod_cast e
  rw [angle]
  unfold value eigenval
  constructor
  · rintro h; rw [h]
  · intro h
    apply Real.strictAntiOn_cos.injOn ⟨(theta_bounds j).1.le,(theta_bounds j).2.le⟩ realangle
    linarith

private def largeRoot : ℝ := (3 + Real.sqrt 5)/2
private def smallRoot : ℝ := (3 - Real.sqrt 5)/2

private theorem golden_product : largeRoot*smallRoot=1 := by
  unfold largeRoot smallRoot
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem golden_sum : largeRoot+smallRoot=3 := by unfold largeRoot smallRoot; ring

private theorem half_value {m : ℕ} (j : Fin m) : AtFraction j 1 2 ↔ value j=1 := by
  simpa [Real.cos_pi_div_two] using atFraction_iff (p:=1) (q:=2) j (by decide) (by decide)

private theorem third_value {m : ℕ} (j : Fin m) : AtFraction j 1 3 ↔ value j=2 := by
  convert atFraction_iff (p:=1) (q:=3) j (by decide) (by decide) using 2 <;>
    norm_num [Real.cos_pi_div_three]

private theorem fifth_value {m : ℕ} (j : Fin m) : AtFraction j 1 5 ↔ value j=largeRoot := by
  rw [atFraction_iff j (by decide) (by decide)]
  norm_num [largeRoot,Real.cos_pi_div_five] <;> ring_nf

private theorem three_fifths_value {m : ℕ} (j : Fin m) : AtFraction j 3 5 ↔ value j=smallRoot := by
  rw [atFraction_iff j (by decide) (by decide)]
  have angle : (3:ℝ)*Real.pi/5=Real.pi-2*(Real.pi/5) := by ring
  push_cast
  rw [angle,Real.cos_pi_sub,Real.cos_two_mul,Real.cos_pi_div_five]
  have e : 1+2*(-(2*((1+Real.sqrt 5)/4)^2-1))=smallRoot := by
    unfold smallRoot
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rw [e]

/-- Exact reciprocal pairs for actual modes of a path, with both orientations. -/
theorem reciprocal_modes_iff {m : ℕ} (j k : Fin m) :
    value j * value k = 1 ↔
      (AtFraction j 1 2 ∧ AtFraction k 1 2) ∨
      (AtFraction j 1 5 ∧ AtFraction k 3 5) ∨
      (AtFraction j 3 5 ∧ AtFraction k 1 5) := by
  simp only [half_value, fifth_value, three_fifths_value]
  constructor
  · intro h
    rcases reciprocal_polynomial j k h with hj | hj
    · exact Or.inl ⟨hj,by simpa [hj] using h⟩
    · have eq : (value j-largeRoot)*(value j-smallRoot)=0 := by
        linear_combination hj - (value j)*golden_sum + golden_product
      have hn : value j ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
      rcases mul_eq_zero.mp eq with e | e
      · have hj' := sub_eq_zero.mp e
        have hp : value j * smallRoot = 1 := by rw [hj',golden_product]
        exact Or.inr (Or.inl ⟨hj',mul_left_cancel₀ hn (h.trans hp.symm)⟩)
      · have hj' := sub_eq_zero.mp e
        have hp : value j * largeRoot = 1 := by rw [hj',mul_comm,golden_product]
        exact Or.inr (Or.inr ⟨hj',mul_left_cancel₀ hn (h.trans hp.symm)⟩)
  · rintro (⟨h,j'⟩|⟨h,j'⟩|⟨h,j'⟩) <;> rw [h,j']
    · simp
    · exact golden_product
    · simpa only [mul_comm smallRoot largeRoot] using golden_product

/-- Order six is exactly the mode at one third of the path denominator. -/
theorem order_six_iff {m : ℕ} (j : Fin m) : modeOrder j=6 ↔ AtFraction j 1 3 := by
  constructor
  · intro h
    let z := root (m+1) ^ (j.val+1)
    have hr := root_primitive (by omega : 0 < m+1)
    have hp : IsPrimitiveRoot z (modeOrder j) := by
      apply IsPrimitiveRoot.iff_orderOf.mpr
      rw [show z=root (m+1)^(j.val+1) from rfl,orderOf_pow' _ (by omega), ← hr.eq_orderOf]
      rfl
    rw [h] at hp
    have neg : z^3 = -1 :=
      (hp.pow_of_dvd (by decide : 3 ≠ 0) (by decide : 3 ∣ 6)).eq_neg_one_of_two_right
    have hn : z+1 ≠ 0 := by
      intro e
      have hz : z = -1 := eq_neg_of_add_eq_zero_left e
      have sq : z^2=1 := by rw [hz]; norm_num
      exact (by decide : ¬ 6 ∣ 2) ((hp.pow_eq_one_iff_dvd 2).mp sq)
    have e : (z+1)*(z^2-z+1)=0 := by linear_combination neg
    have hpoly := (mul_eq_zero.mp e).resolve_left hn
    have hv : 1+z+z⁻¹ = 2 := by
      field_simp [hp.ne_zero (by decide)]
      linear_combination hpoly
    apply (third_value j).mpr
    have hv' : (value j : ℂ)=2 := (exp_factor j).symm.trans hv
    exact_mod_cast hv'
  · intro h
    have he : m+1=3*(j.val+1) := by unfold AtFraction at h; omega
    unfold modeOrder
    rw [he,show 2*(3*(j.val+1))=6*(j.val+1) by ring,
      Nat.gcd_eq_right (by exact dvd_mul_left _ _),Nat.mul_div_cancel _ (by omega)]

/-- The product-two triples in the weight-one branch. -/
def FullWeight {m : ℕ} (p : Fin m × Fin m × Fin m) : Prop :=
  frequencyProduct p=2 ∧ (modeOrder p.1=6 ∨ modeOrder p.2.1=6 ∨ modeOrder p.2.2=6)

private theorem full_tag_iff {d : ℕ} : orderTag d = 1 ↔ d = 6 := by
  constructor
  · intro h
    by_contra hn
    unfold orderTag at h
    simp only [if_neg hn] at h
    split_ifs at h <;> norm_num at h
  · rintro rfl
    norm_num [orderTag]

/-- On product-two triples, having order six is equivalent to the (1,0,0) weight pattern. -/
theorem full_weight_iff_pattern {m : ℕ} (i j k : Fin m) (hit : frequencyProduct (i,j,k)=2) :
    FullWeight (i,j,k) ↔
    [orderTag (modeOrder i), orderTag (modeOrder j), orderTag (modeOrder k)].Perm [1,0,0] := by
  let tags := [orderTag (modeOrder i),orderTag (modeOrder j),orderTag (modeOrder k)]
  have mem : FullWeight (i,j,k) ↔ 1 ∈ tags := by
    simp [FullWeight,hit,tags,eq_comm (a:=1),full_tag_iff]
  rw [mem]
  constructor
  · intro h
    rcases mode_order_patterns_refined i j k hit with hp | hp
    · exact hp
    · have impossible : (1:ℕ) ∈ [2,3,3] := hp.mem_iff.mp h
      simp at impossible
  · intro hp
    exact hp.mem_iff.mpr (by simp)

private def anchored (n a b c : ℕ) : Prop :=
  a=n ∧ ((2*b=3*n ∧ 2*c=3*n) ∨ (5*b=3*n ∧ 5*c=9*n) ∨ (5*b=9*n ∧ 5*c=3*n))

private theorem anchored_iff {n : ℕ} (hn : 0<n) (i j k : Fin (3*n-1)) :
    (value i=2 ∧ frequencyProduct (i,j,k)=2) ↔ anchored n (i.val+1) (j.val+1) (k.val+1) := by
  have hprod : (value i=2 ∧ frequencyProduct (i,j,k)=2) ↔
      (value i=2 ∧ value j*value k=1) := by
    unfold frequencyProduct
    constructor <;> rintro ⟨hi,h⟩
    · rw [hi] at h
      exact ⟨hi,by linarith⟩
    · rw [hi,h]
      norm_num
  rw [hprod, ← third_value,reciprocal_modes_iff]
  unfold anchored AtFraction
  omega

private def cyclicAnchored (n a b c : ℕ) : Prop :=
  anchored n a b c ∨ anchored n b c a ∨ anchored n c a b

private theorem full_iff {n : ℕ} (hn : 0<n) (i j k : Fin (3*n-1)) :
    FullWeight (i,j,k) ↔ cyclicAnchored n (i.val+1) (j.val+1) (k.val+1) := by
  unfold FullWeight cyclicAnchored
  simp only [Prod.fst, Prod.snd,order_six_iff,third_value]
  rw [← anchored_iff hn i j k, ← anchored_iff hn j k i, ← anchored_iff hn k i j]
  simp only [frequencyProduct,mul_comm,mul_left_comm,mul_assoc]
  tauto

private abbrev Triple := ℕ × ℕ × ℕ

private def evenRows (n : ℕ) : Finset Triple :=
  if 2 ∣ n then {(n,3*n/2,3*n/2),(3*n/2,n,3*n/2),(3*n/2,3*n/2,n)} else ∅

private def fifthRows (n : ℕ) : Finset Triple :=
  if 5 ∣ n then
    {(n,3*n/5,9*n/5),(n,9*n/5,3*n/5),(3*n/5,n,9*n/5),
     (3*n/5,9*n/5,n),(9*n/5,n,3*n/5),(9*n/5,3*n/5,n)}
  else ∅

set_option maxHeartbeats 2000000 in
private theorem rows_iff (n a b c : ℕ) :
    (a,b,c) ∈ evenRows n ∪ fifthRows n ↔ cyclicAnchored n a b c := by
  have two (x : ℕ) : 2*x=3*n ↔ 2 ∣ n ∧ x=3*n/2 := by omega
  have fifth (x : ℕ) : 5*x=3*n ↔ 5 ∣ n ∧ x=3*n/5 := by omega
  have threeFifths (x : ℕ) : 5*x=9*n ↔ 5 ∣ n ∧ x=9*n/5 := by omega
  unfold cyclicAnchored anchored evenRows fifthRows
  simp only [two, fifth, threeFifths]
  by_cases h₂ : 2 ∣ n <;> by_cases h₅ : 5 ∣ n <;>
    simp [h₂,h₅,Prod.mk.injEq] <;> grind only

private def indexTriple {m : ℕ} (p : Fin m × Fin m × Fin m) : Triple :=
  (p.1.val+1,p.2.1.val+1,p.2.2.val+1)

private noncomputable def fullModes (n : ℕ) : Finset (Fin (3*n-1) × Fin (3*n-1) × Fin (3*n-1)) := by
  classical
  exact Finset.univ.filter FullWeight

private theorem full_image {n : ℕ} (hn : 0<n) :
    (fullModes n).image indexTriple = evenRows n ∪ fifthRows n := by
  classical
  ext ⟨a,b,c⟩
  rw [Finset.mem_image,rows_iff]
  constructor
  · rintro ⟨⟨i,j,k⟩,hm,he⟩
    have hc := (full_iff hn i j k).mp (by simpa [fullModes] using hm)
    simp only [indexTriple,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact hc
  · intro h
    have bounds : (0<a ∧ a<3*n) ∧ (0<b ∧ b<3*n) ∧ (0<c ∧ c<3*n) := by
      unfold cyclicAnchored anchored at h
      omega
    let i : Fin (3*n-1) := ⟨a-1,by omega⟩
    let j : Fin (3*n-1) := ⟨b-1,by omega⟩
    let k : Fin (3*n-1) := ⟨c-1,by omega⟩
    have hi : i.val+1=a := by dsimp [i]; omega
    have hj : j.val+1=b := by dsimp [j]; omega
    have hk : k.val+1=c := by dsimp [k]; omega
    refine ⟨(i,j,k),?_,by simp [indexTriple,hi,hj,hk]⟩
    simp only [fullModes,Finset.mem_filter,Finset.mem_univ,true_and]
    apply (full_iff hn i j k).mpr
    simpa only [hi,hj,hk] using h

private theorem rows_card {n : ℕ} (hn : 0<n) :
    (evenRows n ∪ fifthRows n).card = (if 2 ∣ n then 3 else 0)+(if 5 ∣ n then 6 else 0) := by
  classical
  have he : 2 ∣ n → n ≠ 3*n/2 := by omega
  have h1 : 5 ∣ n → n ≠ 3*n/5 := by omega
  have h2 : 5 ∣ n → n ≠ 9*n/5 := by omega
  have h3 : 5 ∣ n → 3*n/5 ≠ 9*n/5 := by omega
  have sep : Disjoint (evenRows n) (fifthRows n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b,c⟩ ha hb
    unfold evenRows at ha
    unfold fifthRows at hb
    split_ifs at ha hb <;> simp_all [Prod.mk.injEq] <;> omega
  rw [Finset.card_union_of_disjoint sep]
  unfold evenRows fifthRows
  by_cases e : 2 ∣ n <;> by_cases f : 5 ∣ n <;>
    simp only [e, f, ↓reduceIte] <;>
    simp_all [Finset.card_insert_of_notMem,Prod.mk.injEq]

/-- Exact contribution of all triples with at least one order six to rational nullity. -/
theorem full_weight_mode_count (n : ℕ) (hn : 0<n) :
    Nat.card {p : Fin (3*n-1) × Fin (3*n-1) × Fin (3*n-1) // FullWeight p} =
      (if 2 ∣ n then 3 else 0)+(if 5 ∣ n then 6 else 0) := by
  classical
  have inj : Function.Injective (@indexTriple (3*n-1)) := by
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩ h
    simp [indexTriple,Prod.mk.injEq] at h
    obtain ⟨hi,hj,hk⟩ := h
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))
  calc
    _ = (fullModes n).card := by simp [fullModes,Nat.card_eq_fintype_card,Fintype.card_subtype]
    _ = ((fullModes n).image indexTriple).card := (Finset.card_image_of_injective _ inj).symm
    _ = _ := by rw [full_image hn,rows_card hn]

end
end A366410

#print axioms A366410.reciprocal_modes_iff
#print axioms A366410.full_weight_mode_count
#print axioms A366410.full_weight_iff_pattern
