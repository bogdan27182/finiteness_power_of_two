import EvenPowerDigits.Search.Bounded
import SparseCore

/-! Section 7. A positive exponent passing the units condition has form
r + 4u with r = 1 or 2. The number of nonzero base-five digits of u
bounds the number of times a new exponent can be chosen. -/

namespace EvenPowerDigits

def weightFive (u : ℕ) : ℕ := ((5 : ℕ).digits u).countP (· != 0)

theorem weightFive_step (u : ℕ) :
    weightFive u = weightFive (u/5) + if u%5 = 0 then 0 else 1 := by
  by_cases hu : u = 0
  · simp [hu]
  unfold weightFive
  rw [Nat.digits_def' (by decide : 1 < 5) (Nat.pos_of_ne_zero hu), List.countP_cons]
  by_cases h : u%5 = 0 <;> simp [h]

theorem units {m : ℕ} (hm : 0 < m) (h : admissible (2^m)) : m%4 = 1 ∨ m%4 = 2 := by
  have hc := h 0
  simp only [digit,pow_zero,Nat.div_one] at hc
  by_cases h0 : m%4 = 0
  · have he := (endings 0 m 4 hm (by decide)).mpr h0
    rw [show (10:ℕ) = 10^(0+1) by rfl, he] at hc
    exact False.elim ((by decide : ¬ 2^4%10^(0+1) < 5) hc)
  by_cases h3 : m%4 = 3
  · have he := (endings 0 m 3 hm (by decide)).mpr h3
    rw [show (10:ℕ) = 10^(0+1) by rfl, he] at hc
    exact False.elim ((by decide : ¬ 2^3%10^(0+1) < 5) hc)
  omega

namespace Search

theorem shift_period (j : ℕ) : j + 1 ≤ 4*5^j := by
  have : j < 5^j := Nat.lt_pow_self (by decide)
  omega

/-- R_(j+1)(e) from the paper, using one period to pass the depth cutoff. -/
def canonical (j e : ℕ) := 2^(e+4*5^j) % 10^(j+1)

theorem canonical_spec (j e : ℕ) {m : ℕ} (hm : j+1 ≤ m) (he : m ≡ e [MOD 4*5^j]) :
    2^m % 10^(j+1) = canonical j e := by
  exact (endings j m _ hm (by have := shift_period j; omega)).mpr
    (he.trans (by simp [Nat.ModEq]))

theorem canonical_low (i e : ℕ) (hi : i < e) :
    digit (canonical i e) i = digit (2^e) i := by
  rw [← canonical_spec i e hi (Nat.ModEq.refl e), digit, pow_succ 10 i,
    Nat.mod_mul_right_div_self, Nat.mod_mod]
  rfl

theorem canonical_self (e : ℕ) (he : 0 < e) :
    canonical e e = 2^e + 5*10^e := by
  have hp : (2:ℕ)^(4*5^e) ≡ 1 [MOD 5^(e+1)] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (Lift.period_iff (Nat.succ_pos e) _).mpr (dvd_refl _)
  have heq : 2^e + 5*10^e = 2^e*(5^(e+1)+1) := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow, pow_succ 5]
    ring
  have hd : 2^(e+1) ∣ 2^e + 5*10^e := by
    rw [heq,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) (Odd.add_one ((by decide : Odd (5:ℕ)).pow)).two_dvd
  have hm : 2^(e + 4*5^e) ≡ 2^e+5*10^e [MOD 10^(e+1)] := by
    have hc := ((by decide : Nat.Coprime 2 5).pow_left (e+1)).pow_right (e+1)
    rw [show (10:ℕ)^(e+1) = 2^(e+1)*5^(e+1) by rw [← mul_pow]; rfl,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by have := shift_period e; omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm,?_⟩
    rw [pow_add 2,heq]
    apply Nat.ModEq.mul_left
    exact hp.trans (by simp [Nat.ModEq])
  unfold canonical
  exact Eq.trans hm (Nat.mod_eq_of_lt (by
    have := Nat.pow_lt_pow_left (by decide : 2 < 10) he.ne'
    rw [pow_succ 10]
    omega))

theorem forced_five (e : ℕ) (he : 0 < e) : digit (canonical e e) e = 5 := by
  rw [canonical_self _ he, digit, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.pow_lt_pow_left (by decide) he.ne')]

/-- Lemma 7.1, including the equality case. -/
theorem first_forbidden (e : ℕ) (he : 0 < e) :
    ∃ b ≤ e, 5 ≤ digit (canonical b e) b ∧
      (∀ i < b, digit (canonical i e) i < 5) ∧ (b = e ↔ admissible (2^e)) := by
  have hex : ∃ i, 5 ≤ digit (canonical i e) i := ⟨e, (forced_five e he).ge⟩
  have hb := Nat.find_min' hex (m := e) (forced_five e he).ge
  have hmin : ∀ i < Nat.find hex, digit (canonical i e) i < 5 :=
    fun i hi => not_le.mp (Nat.find_min hex hi)
  refine ⟨_, hb, Nat.find_spec hex, hmin, ?_⟩
  constructor
  · intro h
    apply (low_iff (Nat.pow_lt_pow_left (by decide : 2 < 10) he.ne')).mp
    intro i hi
    rw [← canonical_low i e hi]
    exact hmin i (h.symm ▸ hi)
  · intro h
    by_contra hn
    have := h (Nat.find hex)
    rw [← canonical_low _ _ (lt_of_le_of_ne hb hn)] at this
    exact (not_le.mpr this) (Nat.find_spec hex)

/-- A later nonzero base-five digit must be placed before the forced 5. -/
theorem next_index {e m i d : ℕ} (he : 0 < e) (hd : 0 < d)
    (hem : m = e+4*5^i*d) (h : admissible (2^m)) : i < e := by
  by_contra! hi
  have hm : e < m := by rw [hem]; exact Nat.lt_add_of_pos_right (by positivity)
  have hc : m ≡ e [MOD 4*5^e] := by
    rw [hem]
    exact (Nat.ModEq.of_dvd (Nat.mul_dvd_mul_left 4 (pow_dvd_pow 5 hi))
      (show e+4*5^i*d ≡ e [MOD 4*5^i] by simp [Nat.ModEq]))
  have hf := forced_five e he
  rw [← canonical_spec e e hm hc,digit,pow_succ 10 e,Nat.mod_mul_right_div_self,
    Nat.mod_mod] at hf
  exact (ne_of_lt (h e)) hf

/-- Split at the lowest nonzero digit. The following tail has one less
nonzero digit, regardless of how many zero digits were skipped. -/
theorem split_weight (u : ℕ) (hu : 0 < u) :
    ∃ i d t : ℕ, 0 < d ∧ d < 5 ∧ u = 5^i * (d+5*t) ∧ weightFive u = weightFive t + 1 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    have hw := weightFive_step u
    by_cases h : u%5 = 0
    · obtain ⟨i,d,t,hd,hd',he,hw'⟩ :=
        ih (u/5) (Nat.div_lt_self hu (by decide)) (by omega)
      refine ⟨i+1,d,t,hd,hd',?_,by rw [hw,if_pos h,hw',add_zero]⟩
      rw [pow_succ', mul_assoc, ← he]
      omega
    · exact ⟨0,u%5,u/5,by omega,by omega,by rw [pow_zero,one_mul,Nat.mod_add_div],
        by rw [hw,if_neg h]⟩

def cap (e : ℕ) : ℕ → ℕ
  | 0 => e
  | h+1 => cap (e + 16 * 5^(e-1)) h

theorem le_cap (e h : ℕ) : e ≤ cap e h := by
  induction h generalizing e with
  | zero => exact le_rfl
  | succ h ih => exact (Nat.le_add_right e _).trans (ih _)

theorem cap_sound {m : ℕ} (h : admissible (2^m)) {e E u k H : ℕ}
    (he : 0 < e) (hE : e ≤ E) (hm : m = e+4*5^k*u) (hu : weightFive u ≤ H) :
    m ≤ cap E H := by
  induction H generalizing e E u k with
  | zero =>
    by_cases h0 : u = 0
    · simpa [hm,h0,cap] using hE
    · obtain ⟨_,_,_,_,_,_,hw⟩ := split_weight u (by omega)
      omega
  | succ H ih =>
    by_cases h0 : u = 0
    · simpa [hm,h0] using hE.trans (le_cap E (H+1))
    obtain ⟨i,d,t,hd,hd',heq,hw⟩ := split_weight u (by omega)
    have hm' : m = e + 4*5^(k+i)*(d+5*t) := by rw [hm,heq,pow_add]; ring
    have hi := next_index he (by omega) hm' h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 5) (show k+i ≤ E-1 by omega)
    rw [cap]
    apply ih (e := e+4*5^(k+i)*d) (u := t) (k := k+i+1) (by omega)
    · apply Nat.add_le_add hE
      calc
        _ ≤ 4*5^(E-1)*4 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpow) (by omega)
        _ = _ := by ring
    · rw [hm',pow_succ 5 (k+i)]; ring
    · omega

end Search

/-- Theorem 1.5, effective finiteness for every weight bound. -/
theorem sparse_bound (H m : ℕ) (h : admissible (2^m)) (hw : weightFive (m/4) ≤ H) :
    m ≤ Search.cap 2 H := by
  by_cases hm : m = 0
  · simp [hm]
  have hr := units (Nat.pos_of_ne_zero hm) h
  exact Search.cap_sound (e := m%4) (k := 0) h (by omega) (by omega)
    (by simpa using (Nat.mod_add_div m 4).symm) hw

end EvenPowerDigits
