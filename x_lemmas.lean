module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Tactic
public import CountingV3.Statement

@[expose] public section

namespace EvenPowerDigits

theorem carry (x i : ℕ) : digit (2*x) (i+1) % 2 = digit x i / 5 := by
  have hd : 10^(i+1) = 2 * (10^i * 5) := by rw [pow_succ]; ring
  simp only [digit, hd, Nat.mul_div_mul_left _ _ (by decide : 0 < 2), ← Nat.div_div_eq_div_mul]
  omega

/-- Doubling gives only even digits precisely when every original digit is at most four.
Zero padding includes the top carry. -/
theorem doubling (x : ℕ) : (∀ i, digit (2*x) i % 2 = 0) ↔ (∀ i, digit x i ≤ 4) := by
  constructor
  · intro h i
    have H := h (i+1)
    rw [carry] at H
    omega
  · intro h i
    cases i with
    | zero => simp [digit]
    | succ i => rw [carry]; have := h i; omega

private theorem order_two (s : ℕ) : orderOf (2 : ZMod (5^(s+1))) = 4*5^s := by
  have hm : orderOf (2 : ZMod 5) = 4 :=
    orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
  let proj := ZMod.castHom (dvd_pow_self 5 (Nat.succ_ne_zero s)) (ZMod 5)
  have hd : 4 ∣ orderOf (2 : ZMod (5^(s+1))) := by
    have h := orderOf_map_dvd proj.toMonoidHom (2 : ZMod (5^(s+1)))
    change orderOf (proj 2) ∣ _ at h
    rw [map_ofNat, hm] at h
    exact h
  have h16 : orderOf ((2 : ZMod (5^(s+1)))^4) = 5^s := by
    convert ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 3 (by decide) s using 1; norm_num
  rw [orderOf_pow_of_dvd (by decide) hd] at h16
  omega

/-- Equality of the last s+1 digits is equivalent to congruence of the exponents
modulo the period, starting at exponent s+1. -/
theorem endings (s m n : ℕ) (hm : s+1 ≤ m) (hn : s+1 ≤ n) :
    2^m % 10^(s+1) = 2^n % 10^(s+1) ↔ m ≡ n [MOD 4*5^s] := by
  change 2^m ≡ 2^n [MOD 10^(s+1)] ↔ _
  rw [show (10:ℕ) = 2*5 by decide, mul_pow,
    ← Nat.modEq_and_modEq_iff_modEq_mul (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)]
  have h2 : 2^m ≡ 2^n [MOD 2^(s+1)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hm)).trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hn)).symm
  rw [and_iff_right h2, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hfin : IsOfFinOrder (2 : ZMod (5^(s+1))) := orderOf_pos_iff.mp (by rw [order_two]; positivity)
  rw [hfin.pow_eq_pow_iff_modEq, order_two]

/-- The two divisibility assertions for the canonical ending. -/
theorem ending_factors (s m : ℕ) (hm : s+1 ≤ m) :
    2^(s+1) ∣ 2^m % 10^(s+1) ∧ ¬ 5 ∣ 2^m % 10^(s+1) := by
  have mod2 : 2^(s+1) ∣ 10^(s+1) := pow_dvd_pow_of_dvd (by decide) _
  have mod5 : 5 ∣ 10^(s+1) := (by decide : 5 ∣ 10).trans (dvd_pow_self _ (Nat.succ_ne_zero s))
  constructor
  · exact (Nat.dvd_mod_iff mod2).mpr (pow_dvd_pow 2 hm)
  · intro h
    have H := (Nat.dvd_mod_iff mod5).mp h
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow H
    norm_num at this

/-- Sum a test function over every length-k decimal word over 0,...,4.
    Stripping the units digit leaves x and reconstructs 10*x+a. -/
def wordSum : ℕ → (ℤ → ℤ) → ℤ
  | 0, g => g 0
  | k+1, g => ∑ a : Fin 5, wordSum k (fun x => g (10*x+(a:ℤ)))

private theorem wordSum_sum {ι : Type} [Fintype ι] (k : ℕ) (g : ι → ℤ → ℤ) :
    wordSum k (fun x => ∑ i, g i x) = ∑ i, wordSum k (g i) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [wordSum, ih]; rw [Finset.sum_comm]

private theorem wordSum_add (k : ℕ) (g h : ℤ → ℤ) :
    wordSum k (fun x => g x + h x) = wordSum k g + wordSum k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih => simp only [wordSum, ih, Finset.sum_add_distrib]

private theorem wordSum_sub (k : ℕ) (g h : ℤ → ℤ) :
    wordSum k (fun x => g x - h x) = wordSum k g - wordSum k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih => simp only [wordSum, ih, Finset.sum_sub_distrib]

private theorem wordSum_mul (k : ℕ) (c : ℤ) (g : ℤ → ℤ) :
    wordSum k (fun x => c*g x) = c*wordSum k g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => simp only [wordSum, ih, Finset.mul_sum]

private theorem wordSum_zero (k : ℕ) : wordSum k (fun _ => 0) = 0 := by
  simpa using wordSum_mul k 0 (fun _ => 0)

/-- The same finite words can be extended in their most significant position. -/
private theorem highDigit (k : ℕ) (g : ℤ → ℤ) :
    wordSum (k+1) g = ∑ a : Fin 5, wordSum k (fun x => g (x+10^k*(a:ℤ))) := by
  induction k generalizing g with
  | zero => simp [wordSum]
  | succ k ih =>
    calc
      _ = ∑ b : Fin 5, ∑ a : Fin 5, wordSum k (fun x => g (10*(x+10^k*(a:ℤ))+(b:ℤ))) := by
        change (∑ b : Fin 5, wordSum (k+1) (fun x => g (10*x+(b:ℤ)))) = _
        exact Finset.sum_congr rfl fun b _ => ih (fun x => g (10*x+(b:ℤ)))
      _ = _ := by
        rw [Finset.sum_comm]; simp only [wordSum]
        congr 1; funext a; congr 1; funext b; congr 1; funext x; congr 1; ring

/-- Modular indicators and the two counts from the note. -/
def hit (n y : ℤ) : ℤ := if n ∣ y then 1 else 0
def f (k : ℕ) (u : ℤ) : ℤ := wordSum k (fun x => hit (2^k) (x-u))
def D (k : ℕ) (u : ℤ) : ℤ := wordSum k (fun x =>
  hit (2^(k+1)) (x-u) - hit (2^(k+1)) (x-u-2^k))

private theorem hit_period (n y t : ℤ) : hit n (y+n*t) = hit n y := by
  simp [hit, dvd_add_left (dvd_mul_right n t)]

private theorem hit_split (n y : ℤ) (hn : n ≠ 0) :
    hit n y = hit (2*n) y + hit (2*n) (y-n) := by
  by_cases h : n ∣ y
  · obtain ⟨q,rfl⟩ := h
    rw [show n*q-n=n*(q-1) by ring, mul_comm 2 n]
    simp only [hit, dvd_mul_right, if_true, mul_dvd_mul_iff_left hn]
    split_ifs <;> omega
  · have h1 : ¬2*n ∣ y := fun v => h ((dvd_mul_left n 2).trans v)
    have h2 : ¬2*n ∣ y-n := fun v => h (by simpa using dvd_add ((dvd_mul_left n 2).trans v) (dvd_refl n))
    simp [hit,h,h1,h2]

private theorem fiveDigits (k : ℕ) (y : ℤ) :
    (∑ a : Fin 5, hit (2^(k+1)) (y+10^k*(a:ℤ))) =
    3*hit (2^(k+1)) y + 2*hit (2^(k+1)) (y-2^k) := by
  obtain ⟨q,hq⟩ := (show Odd ((5:ℤ)^k) from (by decide : Odd (5:ℤ)).pow)
  let n : ℤ := 2^k
  have h10 : (10:ℤ)^k = n*(2*q+1) := by rw [← hq, ← mul_pow]; rfl
  have he (a : ℤ) : hit (2*n) (y+10^k*(2*a)) = hit (2*n) y := by
    rw [h10, show y+n*(2*q+1)*(2*a)=y+(2*n)*((2*q+1)*a) by ring, hit_period]
  have ho (a : ℤ) : hit (2*n) (y+10^k*(2*a+1)) = hit (2*n) (y-n) := by
    rw [h10, show y+n*(2*q+1)*(2*a+1)=(y-n)+(2*n)*(2*q*a+q+a+1) by ring, hit_period]
  rw [pow_succ']; change (∑ a : Fin 5, hit (2*n) (y+10^k*(a:ℤ))) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, zero_add, mul_zero]
  have h1 := ho 0; have h2 := he 1; have h3 := ho 1; have h4 := he 2
  norm_num only at h1 h2 h3 h4 ⊢
  simp only [h1,h2,h3,h4]; dsimp [n] at *; linarith

/-- Integer recurrence for appending the high digit. -/
theorem lift_count (k : ℕ) (u : ℤ) : 2*f (k+1) u = 5*f k u + D k u := by
  let E := fun x : ℤ => hit (2^(k+1)) (x-u)
  let O := fun x : ℤ => hit (2^(k+1)) (x-u-2^k)
  have coarse : f k u = wordSum k E + wordSum k O := by
    rw [← wordSum_add]; unfold f; congr 1; funext x
    simpa [E,O,pow_succ'] using hit_split (2^k) (x-u) (by positivity)
  have difference : D k u = wordSum k E - wordSum k O := wordSum_sub k E O
  have fine : f (k+1) u = 3*wordSum k E + 2*wordSum k O := by
    unfold f; rw [highDigit, ← wordSum_sum, ← wordSum_mul, ← wordSum_mul, ← wordSum_add]
    congr 1; funext x; simpa [E,O,add_sub_right_comm] using fiveDigits k (x-u)
  rw [coarse,difference,fine]; ring

theorem parent_exists (k : ℕ) (u a : ℤ) (hp : 2 ∣ u-a) :
    ∃ v : ℤ, 2^(k+2) ∣ 10*v+a-u := by
  obtain ⟨b,hb⟩ := hp
  have cp : IsCoprime (5:ℤ) (2^(k+1)) :=
    (show IsCoprime (5:ℤ) 2 from ⟨1,-2,by norm_num⟩).pow_right
  obtain ⟨s,t,ht⟩ := cp
  refine ⟨s*b,-t*b,?_⟩
  rw [show (2:ℤ)^(k+2) = 2*2^(k+1) by rw [pow_succ']]
  linear_combination 2*b*ht - hb

/-- An integer representative of the 2-adic parent (u-a)/10 modulo 2^(k+1). -/
noncomputable def parent (k : ℕ) (u a : ℤ) : ℤ :=
  if h : 2 ∣ u-a then (parent_exists k u a h).choose else 0

private theorem hit_congr (n y z : ℤ) (h : n ∣ y-z) : hit n y = hit n z := by
  obtain ⟨t,ht⟩ := h
  have hy : y=z+n*t := by linarith
  rw [hy,hit_period]

theorem strip (k : ℕ) (x v a u : ℤ) (hv : 2^(k+1) ∣ 10*v+a-u) :
    hit (2^(k+1)) (10*x+a-u) = hit (2^k) (x-v) := by
  calc
    _ = hit (2^(k+1)) (10*(x-v)) := by
      apply hit_congr
      rwa [show 10*x+a-u-10*(x-v)=10*v+a-u by ring]
    _ = _ := by
      have cp : IsCoprime ((2:ℤ)^k) 5 :=
        (show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow_left
      have iff5 : (2:ℤ)^k ∣ 5*(x-v) ↔ (2:ℤ)^k ∣ x-v :=
        ⟨cp.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h 5⟩
      simp only [hit, show (2:ℤ)^(k+1)=2*2^k by rw [pow_succ'],
        show 10*(x-v)=2*(5*(x-v)) by ring, mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0), iff5]

/-- Strip the units digit. The parity-compatible terms use the
    finite-quotient representative of the 2-adic parent at the needed precision. -/
theorem difference_transfer (k : ℕ) (u : ℤ) :
    D (k+1) u = ∑ a : Fin 5, if 2 ∣ u-(a:ℤ) then D k (parent k u a) else 0 := by
  unfold D; rw [wordSum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : 2 ∣ u-(a:ℤ)
  · rw [if_pos hp]
    let v := parent k u a
    have hv : (2:ℤ)^(k+2) ∣ 10*v+a-u := by
      simpa [v,parent,dif_pos hp] using (parent_exists k u a hp).choose_spec
    have hs : (2:ℤ)^(k+2) ∣ 10*(v+2^k)+a-(u+2^(k+1)) := by
      obtain ⟨c,hc⟩ := hv
      refine ⟨c+2,?_⟩
      linear_combination hc
    congr 1; funext x
    rw [strip (k+1) x v a u hv]
    have step := strip (k+1) x (v+2^k) a (u+2^(k+1)) hs
    simpa [v,sub_add_eq_sub_sub] using congrArg (fun w => hit (2^(k+1)) (x-v) - w) step
  · rw [if_neg hp, ← wordSum_zero k]
    congr 1; funext x
    have hd : (2:ℤ) ∣ 2^(k+2) := dvd_pow_self _ (by omega)
    have he : (2:ℤ) ∣ 2^(k+1) := dvd_pow_self _ (by omega)
    have h1 : ¬ (2:ℤ)^(k+2) ∣ 10*x+a-u := fun h => hp (by have := hd.trans h; omega)
    have h2 : ¬ (2:ℤ)^(k+2) ∣ 10*x+a-u-2^(k+1) := fun h => hp (by have := hd.trans h; omega)
    simp [hit,h1,h2]

end EvenPowerDigits
