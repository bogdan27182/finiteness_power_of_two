import EvenPowerDigits.Tables.Consequences
import EvenPowerDigits.Search.AnyWeight

namespace EvenPowerDigits.Search.Table


open Finset Lift

/-!
For positive depths at which the cutoff is below the period,
every accepted representative is already an exponent in range.
The direct small check accounts for the difference between R j m
and the ordinary zero-padded power when m < j.
-/

variable {N n j c m d k a : ℕ}

theorem actual_power (hj : 0 < j) (hm : j ≤ m) (hp : N < period j) (hn : m ≤ N) :
    passesLow j (2^m) ↔ m ∈ nodes N j := by
  rw [mem_nodes]
  have hr : 2^m ≡ R j m [MOD 10^j] := by
    rw [← R_of_congr hj hm (Nat.ModEq.refl _)]
    exact (Nat.mod_modEq _ _).symm
  exact ⟨fun h => ⟨hn.trans_lt hp,hn,h.congr hr⟩,fun h => h.good.congr hr.symm⟩

theorem actual_above_ten (hj : 0 < j) (hj' : j ≤ 80) (hp : N < period j)
    (hm : 10 < m) (hn : m ≤ N) :
    passesLow j (2^m) ↔ m ∈ nodes N j := by
  rcases le_or_gt j m with h|h
  · exact actual_power hj h hp hn
  have he : 2^m < 10^j := lt_trans (Nat.pow_lt_pow_left (by decide : 2 < 10)
    (by omega : m ≠ 0)) (Nat.pow_lt_pow_right (by decide) h)
  rw [low_iff he,small m (by omega),mem_nodes]
  exact ⟨by omega,fun he => (h.not_ge (AnyWeight.height hj he)).elim⟩

/-- Adding one digit to the test accounts for the carry into the next
decimal place when the power is doubled. -/
theorem even_prefix (m k : ℕ) :
    (∀ i < k+1, Even (digit (2^(m+1)) i)) ↔ passesLow k (2^m) := by
  rw [pow_succ']
  simp_rw [Nat.even_iff]
  constructor
  · intro h i hi
    have hc := h (i+1) (by omega)
    rw [EvenPowerDigits.carry] at hc
    omega
  intro h i hi
  cases i with
  | zero => simp [digit]
  | succ i =>
    rw [EvenPowerDigits.carry]
    have := h i (by omega)
    omega

/-- The least test lengths, first on the digits of 2^m and then
on the parity of the digits of 2^n, always starting at the units. -/
def Shortest (N j : ℕ) : Prop :=
  IsLeast {k : ℕ | ∀ m : ℕ, 10 < m → m ≤ N → ∃ i < k, 5 ≤ digit (2^m) i} (j+1) ∧
  IsLeast {k : ℕ | ∀ n : ℕ, 11 < n → n ≤ N+1 → ∃ i < k, Odd (digit (2^n) i)} (j+2)

theorem Row.shortest (h : Row N n j c m d) (hj : 10 < j) (hj' : j < 80)
    (hp : N < period (j+1)) (hm : j ≤ m) : Shortest N j := by
  obtain ⟨⟨hN,hg,_⟩,_⟩ := h.sharp (by omega) hj' hm
  have he (a : ℕ) (ha : 10 < a) (haN : a ≤ N) : ∃ i < j+1, 5 ≤ digit (2^a) i := by
    by_contra! hpass
    have hh := (actual_above_ten (by omega) hj' hp ha haN).mp hpass
    have hz := h.later (j+1) (by omega) hj'
    rw [count,if_neg (by omega)] at hz
    exact (card_pos.mpr ⟨a,hh⟩).ne' hz
  refine ⟨⟨he,?_⟩,⟨?_,?_⟩⟩
  · intro k hk
    by_contra! hl
    obtain ⟨i,hi,hu⟩ := hk m (by omega) hN
    exact hu.not_gt (hg i (by omega))
  · intro a ha hx
    by_contra! hpass
    simp only [Nat.not_odd_iff_even] at hpass
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    have hh := (even_prefix b (j+1)).mp hpass
    obtain ⟨i,hi,hu⟩ := he b (by omega) (by omega)
    exact hu.not_gt (hh i hi)
  intro k hk
  by_contra! hl
  obtain ⟨i,hi,hu⟩ := hk (m+1) (by omega) (by omega)
  exact (Nat.not_odd_iff_even.mpr ((even_prefix m j).mpr hg i (by omega))) hu

end EvenPowerDigits.Search.Table
