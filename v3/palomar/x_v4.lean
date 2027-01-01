module

public import x_lemmas

@[expose] public section


/-!
Selected results from *Counting powers of two with few odd decimal digits*.

The digit positions are sets of natural numbers. The proof of the counting
bound uses an injection into the product of admissible endings and period
indices. The last three comparisons concern the constants in Appendix A.
They do not establish the analytic estimates or the finite vector bounds.

The modules in EvenPowerDigits build on these results.
-/

namespace EvenPowerDigits

/-- Decimal positions are numbered from zero, with leading zeros allowed. -/
def oddPositions (x : ℕ) : Set ℕ := {i | Odd (digit x i)}

def largePositions (x : ℕ) : Set ℕ := {i | 5 ≤ digit x i}

theorem finite_largePositions (x : ℕ) : (largePositions x).Finite := by
  refine (Set.finite_Iio x).subset ?_
  intro i hi
  change 5 ≤ digit x i at hi
  change i < x
  by_contra! h
  have hx : x < 10 ^ i := lt_of_le_of_lt h (Nat.lt_pow_self (by decide))
  simp [digit, Nat.div_eq_of_lt hx] at hi

/-- The carry from each digit is the parity of the digit immediately above it. -/
theorem oddPositions_double (x : ℕ) :
    oddPositions (2 * x) = Nat.succ '' largePositions x := by
  ext i
  cases i with
  | zero => simp [oddPositions, digit, Nat.odd_iff]
  | succ i =>
    simp only [oddPositions, largePositions, Set.mem_ofPred, Set.mem_image,
      Nat.succ.injEq, exists_eq_right, Nat.odd_iff, carry]
    have : digit x i < 10 := Nat.mod_lt _ (by decide)
    omega

/-- Equation (1), including the possible extra leading digit. -/
theorem doubling_count (x : ℕ) :
    (oddPositions (2 * x)).ncard = (largePositions x).ncard := by
  rw [oddPositions_double, Set.ncard_image_of_injective _ Nat.succ_injective]

theorem finite_oddPositions_double (x : ℕ) : (oddPositions (2 * x)).Finite := by
  rw [oddPositions_double]
  exact (finite_largePositions x).image Nat.succ

theorem power_digit_bound_iff (m K : ℕ) :
    (oddPositions (2 ^ (m+1))).ncard ≤ K ↔ (largePositions (2 ^ m)).ncard ≤ K := by
  rw [pow_succ', doubling_count]

private theorem combine_ending (j a b : ℕ) (ha : 2^j ∣ a) (hb : 2^j ∣ b)
    (h : a ≡ b [MOD 5^j]) : a ≡ b [MOD 10^j] := by
  rw [show (10:ℕ) = 2*5 by decide, mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul
    (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j)).mp
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr hb).symm, h⟩

private def unitCycle (s : ℕ) (i : Fin (4*5^s)) : (ZMod (5^(s+1)))ˣ :=
  ZMod.unitOfCoprime (2^(s+1+i.val))
    (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)

private theorem cycle_bijective (s : ℕ) : Function.Bijective (unitCycle s) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j h
    have h5 : 2^(s+1+i.val) ≡ 2^(s+1+j.val) [MOD 5^(s+1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      exact congrArg Units.val h
    have h10 := combine_ending _ _ _ (pow_dvd_pow 2 (Nat.le_add_right _ _))
        (pow_dvd_pow 2 (Nat.le_add_right _ _)) h5
    have hP := (endings s _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mp h10
    apply Fin.ext
    exact (hP.add_left_cancel' (s+1)).eq_of_lt_of_lt i.isLt j.isLt
  · rw [Fintype.card_fin, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow (by decide : Nat.Prime 5) (Nat.succ_pos s)]
    exact Nat.mul_comm _ _

/-- Lemma 2.1, with j = s+1. The witness is unique within one complete period. -/
theorem ending_iff (s W : ℕ) (hW : W < 10^(s+1)) :
    (∃! i : Fin (4*5^s), 2^(s+1+i.val) % 10^(s+1) = W) ↔
      2^(s+1) ∣ W ∧ ¬ 5 ∣ W := by
  constructor
  · rintro ⟨i, hi, _⟩
    rw [← hi]
    exact ending_factors s _ (Nat.le_add_right _ _)
  · rintro ⟨h2,h5⟩
    have cp : W.Coprime (5^(s+1)) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm.pow_right _
    obtain ⟨i, hi⟩ := (cycle_bijective s).surjective (ZMod.unitOfCoprime W cp)
    have h5' : 2^(s+1+i.val) ≡ W [MOD 5^(s+1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      exact congrArg Units.val hi
    have hiW : 2^(s+1+i.val) % 10^(s+1) = W := by
      have h := combine_ending _ _ _ (pow_dvd_pow 2 (Nat.le_add_right _ _)) h2 h5'
      exact Eq.trans h (Nat.mod_eq_of_lt hW)
    refine ⟨i,hiW,?_⟩
    intro k hk
    have hP := (endings s _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mp
      (hk.trans hiW.symm)
    exact Fin.ext ((hP.add_left_cancel' (s+1)).eq_of_lt_of_lt k.isLt i.isLt)

theorem largePositions_suffix (x j : ℕ) :
    largePositions (x % 10^j) ⊆ largePositions x := by
  intro i hi
  change 5 ≤ digit (x % 10^j) i at hi
  change 5 ≤ digit x i
  by_cases h : i < j
  · have hd : 10^i * 10 ∣ 10^j := by
      rw [← pow_succ]
      exact pow_dvd_pow _ h
    unfold digit at *
    rwa [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
      Nat.mod_mul_right_div_self] at hi
  · have hx : x % 10^j < 10^i :=
      lt_of_lt_of_le (Nat.mod_lt x (by positivity))
        (Nat.pow_le_pow_right (by decide) (by omega))
    simp [digit, Nat.div_eq_of_lt hx] at hi

/-- All length-j words, including leading zeros, passing the first test. -/
noncomputable def admissibleWords (j K : ℕ) : Finset ℕ :=
  (Finset.range (10^j)).filter fun w => 2^j ∣ w ∧ (largePositions w).ncard ≤ K

/-- S_K(X) with positive exponents up to and including X. -/
noncomputable def powerCount (K X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => (oddPositions (2^n)).ncard ≤ K).card

/-- Lemma 2.2, written for S_K(N+1) and j=s+1. The factor
N / P + 1 equals the ceiling of (N + 1) / P for positive P. -/
theorem one_block_count (s K N : ℕ) :
    powerCount K (N+1) ≤
      s+1 + (admissibleWords (s+1) K).card * (N / (4*5^s) + 1) := by
  let P := 4*5^s
  let A := (Finset.range (N+1)).filter fun m => (largePositions (2^m)).ncard ≤ K
  have shift : A.card = powerCount K (N+1) := by
    refine Finset.card_bij (fun m _ => m+1) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩,
        (power_digit_bound_iff m K).mpr hk⟩
    · intro a _ b _ he
      exact Nat.succ.inj he
    · intro n hn
      obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hn
      obtain ⟨hpos,hN⟩ := Finset.mem_Icc.mp hn
      cases n with
      | zero => omega
      | succ m =>
        exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (power_digit_bound_iff m K).mp hk⟩,rfl⟩
  let B := A.filter fun m => ¬ m < s+1
  have small : (A.filter fun m => m < s+1).card ≤ s+1 := by
    apply le_trans (b := (Finset.range (s+1)).card)
    · exact Finset.card_le_card fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    · exact (Finset.card_range _).le
  have large : B.card ≤ (admissibleWords (s+1) K).card * (N / P + 1) := by
    let T := admissibleWords (s+1) K ×ˢ Finset.range (N / P + 1)
    suffices B.card ≤ T.card by simpa [T] using this
    apply Finset.card_le_card_of_injOn (fun m => (2^m % 10^(s+1), m / P))
    · intro m hm
      obtain ⟨hm,hj⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hm
      have hmN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mod_lt _ (by positivity)), (ending_factors s m (le_of_not_gt hj)).1,
        le_trans (Set.ncard_le_ncard (largePositions_suffix _ _) (finite_largePositions _)) hk⟩,
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hmN))⟩
    · intro m hm n hn he
      have hm' := le_of_not_gt (Finset.mem_filter.mp hm).2
      have hn' := le_of_not_gt (Finset.mem_filter.mp hn).2
      have hr : m % P = n % P := (endings s m n hm' hn').mp (congrArg Prod.fst he)
      have hd : m / P = n / P := congrArg Prod.snd he
      calc
        m = m % P + P * (m / P) := (Nat.mod_add_div m P).symm
        _ = n % P + P * (n / P) := by rw [hr, hd]
        _ = n := Nat.mod_add_div n P
  rw [← shift, ← Finset.card_filter_add_card_filter_not (s := A) (fun m => m < s+1)]
  exact Nat.add_le_add small large

/-- The two decay tests in Appendix A, before the final comparison of exponents. -/
theorem geometric_rate_real :
    (6 / 5 : ℝ)^8 * 2.500012 < 3.295^4 * 1.41 := by
  norm_num

theorem error_rate_real :
    ((2.500012 : ℝ) / 2.499988)^200 * 3.295^12 * (1.41 / 2.500012)^25 < 1 := by
  norm_num

/-- Integer comparison for λ^20000 < G^600 5^11127. -/
theorem exponent_integer :
    2500012^20000 * 1000^600 < 2007^600 * 5^11127 * 1000000^20000 := by
  decide +kernel

/-- The strict gap in Theorem 1.2 needed to absorb the fixed power of log X. -/
theorem exponent_lt :
    Real.log 2.500012 / Real.log 5 -
      3 / 100 * (Real.log 2.007 / Real.log 5) < 0.55635 := by
  rw [show (2.500012 : ℝ) = 2500012 / 1000000 by norm_num,
      show (2.007 : ℝ) = 2007 / 1000 by norm_num,
      show (0.55635 : ℝ) = 11127 / 20000 by norm_num]
  have cmp : ((2500012 : ℝ) / 1000000) ^ 20000 <
      ((2007 : ℝ) / 1000) ^ 600 * 5 ^ 11127 := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast exponent_integer
  have h := Real.log_lt_log (by positivity) cmp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← mul_div_assoc, ← sub_div, div_lt_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  linarith only [h]

end EvenPowerDigits
