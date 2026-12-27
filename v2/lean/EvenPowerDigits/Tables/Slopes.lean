import EvenPowerDigits.Tables.Accumulator

/-!
Between depths 19 and 38 the remaining digits are affine modulo 10^k.
This congruence is valid for *all* continuation parameters, so both
successful and unsuccessful tests are accounted for.
-/

namespace EvenPowerDigits.Search.Table

open Finset Lift

variable {N j k e x v u a g p : ℕ}

theorem div_congr {b m x y : ℕ} (h : x ≡ y [MOD b*m]) :
    x / b ≡ y / b [MOD m] := by
  rw [Nat.ModEq,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
    show x%(b*m) = y%(b*m) from h]

theorem mul_step (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period j [MOD modulus]) (d : ℕ) :
    a*g^d % modulus ≡ 2^(e + period j*d + period 80) [MOD modulus] := by
  refine (Nat.mod_modEq _ _).trans ((ha.mul (hg.pow _)).trans ?_)
  rw [← pow_mul,← pow_add,add_right_comm]

theorem pow_step (hj : 0 < j) (hg : g ≡ 2^period j [MOD modulus]) :
    g^5 % modulus ≡ 2^period (j+1) [MOD modulus] := by
  refine (Nat.mod_modEq _ _).trans ((hg.pow _).trans ?_)
  rw [P_next hj,pow_mul]

theorem mul_eq (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period j [MOD modulus]) (d : ℕ) :
    a*g^d % modulus = R 80 (e + period j*d) :=
  (Nat.mod_mod _ _).symm.trans (mul_step ha hg d)

structure Slope (j k e x v : ℕ) : Prop where
  even : 2^k ∣ v
  affine : ∀ t, R 80 (e + period j*t) / 10^j ≡ x + v*t [MOD 10^k]

theorem Slope.start (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period 19 [MOD modulus]) :
    Slope 19 19 e (a % 10^38 / 10^19) (a * (g-1) % 10^38 / 10^19) := by
  have ha' : 2^80 ∣ a := (ha.dvd_iff (by decide : 2^80 ∣ modulus)).mpr
    (pow_dvd_pow _ (by have := P_ge 80; omega))
  have hg' : g ≡ 1 [MOD 5^19] := by
    refine (hg.of_dvd (by decide : 5^19 ∣ modulus)).trans ?_
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (period_iff (by decide : 0 < 19) _).mpr (dvd_refl _)
  have hd : 5^19 ∣ g-1 := by
    by_cases hp : 1 ≤ g
    · exact (Nat.modEq_iff_dvd' hp).mp hg'.symm
    rw [show g-1 = 0 by omega]
    exact dvd_zero _
  let v := a*(g-1) % 10^38
  have hv : 10^19 * 2^19 ∣ v := by
    refine (Nat.dvd_mod_iff (by decide : 10^19 * 2^19 ∣ 10^38)).mpr ?_
    rw [show (10:ℕ)^19 * 2^19 = 2^38 * 5^19 by decide]
    exact Nat.mul_dvd_mul ((pow_dvd_pow _ (by decide : 38 ≤ 80)).trans ha') hd
  have hv' : 10^19 ∣ v := (dvd_mul_right _ _).trans hv
  refine ⟨(Nat.dvd_div_iff_mul_dvd hv').mpr hv,fun t => ?_⟩
  have he : a*g^t % modulus ≡ a%10^38 + v*t [MOD 10^38] :=
    ((Nat.mod_modEq _ _).of_dvd (by decide : 10^38 ∣ modulus)).trans
      ((affine_mod ha' hg' t).trans
        ((Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right _)).symm)
  rw [mul_eq ha hg,show (10:ℕ)^38 = 10^19*10^19 by decide] at he
  have hh := div_congr he
  rw [show v*t = 10^19*(v/10^19*t) by rw [← mul_assoc,Nat.mul_div_cancel' hv'],
    Nat.add_mul_div_left _ _ (by decide)] at hh
  exact hh

theorem Slope.digit_eq (h : Slope j (k+1) e x v) (hj : j < 80) (d : ℕ) :
    digit (R (j+1) (e + period j*d)) j = (x + d*v)%10 := by
  rw [full_digit hj,mul_comm d v]
  exact (h.affine d).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))

theorem Slope.step (h : Slope j (k+1) e x v) (hj : 0 < j) (d : ℕ) :
    Slope (j+1) k (e + period j*d) ((x+d*v)/10) (v/2) := by
  have h₀ : 2 ∣ v := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h.even
  refine ⟨(Nat.dvd_div_iff_mul_dvd h₀).mpr (by rw [← pow_succ']; exact h.even),
    fun t => ?_⟩
  have hh := h.affine (d + 5*t)
  rw [show e + period j*(d + 5*t) = e + period j*d + period (j+1)*t by
    rw [P_next hj]; ring,show x+v*(d+5*t)=x+d*v+10*(v/2*t) by
      calc
        _ = x+d*v+5*((v/2*2)*t) := by rw [Nat.div_mul_cancel h₀]; ring
        _ = _ := by ring,pow_succ'] at hh
  have h' := div_congr hh
  rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.add_mul_div_left _ _ (by decide)] at h'
  exact h'

end EvenPowerDigits.Search.Table
