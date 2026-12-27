import EvenPowerDigits.Tables.Slopes

/-! Exactness of the traversal over the affine block. -/

namespace EvenPowerDigits.Search.Table

open Finset Lift

variable {N j k e e₀ x v u a g p ℓ : ℕ}

theorem cutoff_iff (he : e₀ ≤ N) (heq : e = e₀ + period 19*u)
    (hp : period j = period 19*p) (d : ℕ) :
    e + period j*d ≤ N ↔ u+d*p ≤ (N-e₀)/period 19 := by
  rw [Nat.le_div_iff_mul_le (P_pos _),Nat.le_sub_iff_add_le he,heq,hp]
  rw [show (u+d*p)*period 19+e₀ = e₀+period 19*u+period 19*p*d by ring]

theorem middle_spec (hN : N ≤ 10^21) (he₀ : e₀ ≤ N)
    (ha : a ≡ 2^(e₀ + period 80) [MOD modulus])
    (hg : g ≡ 2^period 19 [MOD modulus]) (hl : ℓ ≤ 80)
    (hj : 0 < j) (hs : j+k = 38) (he : Node N j e)
    (heq : e = e₀ + period 19*u) (hp : period j = period 19*p)
    (h : Slope j k e x v) :
    Accum ℓ (middle a g ((N-e₀)/period 19) k x v u p) (tally N ℓ j e) := by
  induction k generalizing j e x v u p with
  | zero =>
    simp only [add_zero] at hs
    subst j
    have hu : u < 2^26 := by
      have := he.cap
      rw [heq,show period 19 = 15258789062500 by decide] at this
      omega
    have hh : a * power g 26 u % modulus = R 80 e := by
      rw [heq,power_spec _ _ _ hu,Nat.mul_mod_mod,mul_eq ha hg]
    have hn : N < e + period 38 :=
      lt_of_le_of_lt hN (lt_of_lt_of_le (by decide : 10^21 < period 38) (Nat.le_add_left _ _))
    simp only [middle,hh]
    exact trail_spec (by decide) (by decide) hl he hn
  | succ k ih =>
    have hp' : period (j+1) = period 19*(5*p) := by rw [P_next hj,hp]; ring
    have step (d : ℕ) (h' : Node N (j+1) (e + period j*d)) :
        Accum ℓ (middle a g ((N-e₀)/period 19) k ((x+d*v)/10) (v/2) (u+d*p) (5*p))
          (tally N ℓ (j+1) (e + period j*d)) :=
      ih (by omega) (by omega) h' (by rw [heq,hp]; ring) hp' (h.step hj d)
    have ht (d : ℕ) (hd : d < 5) : Node N (j+1) (e + period j*d) ↔
        (x+d*v)%10 < 5 ∧ u+d*p ≤ (N-e₀)/period 19 := by
      rw [he.lift hj hd,h.digit_eq (by omega),cutoff_iff he₀ heq hp]
    simp only [middle,show 38-(k+1)=j by omega]
    by_cases hcut : p > (N-e₀)/period 19
    · have hlast : N < e + period j := by
        have := cutoff_iff he₀ heq hp 1
        rw [mul_one,one_mul] at this
        omega
      rw [one_split he hj hlast]
      simp only [if_pos hcut]
      have ht₀ := ht 0 (by decide)
      simp only [mul_zero,zero_mul,add_zero] at ht₀
      have hu := (cutoff_iff he₀ heq hp 0).mp (by simpa using he.cap)
      simp only [zero_mul,add_zero] at hu
      rw [and_iff_left hu] at ht₀
      by_cases hc : Node N (j+1) e
      · have := step 0 (by simpa using hc)
        simpa only [mul_zero,zero_mul,add_zero,if_pos (ht₀.mp hc)] using (bump_spec ℓ j).then_do this
      simp only [if_neg (mt ht₀.mpr hc),tally_invalid (Nat.succ_pos _) hc,add_zero]
      exact bump_spec _ _
    rw [he.split hj]
    simp only [if_neg hcut]
    apply (bump_spec ℓ j).then_do
    apply each_spec
    intro d hd
    by_cases hc : Node N (j+1) (e+period j*d)
    · simp only [if_pos ((ht d hd).mp hc)]
      exact step d hc
    simp only [if_neg (mt (ht d hd).mpr hc),tally_invalid (Nat.succ_pos _) hc]
    exact Accum.same _

end EvenPowerDigits.Search.Table
