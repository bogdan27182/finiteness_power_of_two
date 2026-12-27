import EvenPowerDigits.Search.CRT

/-! The exact stride and the five possible next digits in Section 7. -/

namespace EvenPowerDigits.Search

open Lift

variable {j k e d : ℕ}

theorem exact_unit (hj : 0 < j) :
    ∃ H : ℤ, (2:ℤ)^period j = 1+5^j*H ∧ H ≡ 3 [ZMOD 5] := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨3,by decide,Int.ModEq.refl _⟩
  | succ j hj ih =>
    obtain ⟨H,he,hH⟩ := ih
    let x := (5:ℤ)^(j-1)
    let B := 2*x*H^2 + 10*x^2*H^3 + 25*x^3*H^4 + 25*x^4*H^5
    refine ⟨H+5*B,?_,(show H+5*B ≡ H [ZMOD 5] by simp [Int.ModEq]).trans hH⟩
    rw [P_next hj,pow_mul,he,pow_succ (5:ℤ) j,
      show (5:ℤ)^j = 5*x by rw [show x = (5:ℤ)^(j-1) by rfl,← pow_succ',
        Nat.sub_add_cancel hj]]
    unfold B
    ring

theorem upper_R (j : ℕ) (e d : ℕ) :
    (digit (R (j+1) (e+period j*d)) j : ℤ) ≡
      2^(e + period (j+1) + period j*d) / 10^j [ZMOD 10] := by
  rw [R_digit_top,R,add_right_comm e]
  rw [pow_succ 10,Nat.mod_mul_right_div_self,Int.natCast_emod,Int.natCast_ediv]
  push_cast
  exact Int.mod_modEq _ _

theorem stride (hj : 0 < j) (e : ℕ) :
    ∃ D : ℤ, 2 ∣ D ∧ ¬ 5 ∣ D ∧
      D ≡ 3*modPower 1 ((e:ℤ)-j) [ZMOD 5] ∧
      ∀ d : ℕ, (digit (R (j+1) (e+period j*d)) j : ℤ) ≡
        digit (R (j+1) e) j + D*d [ZMOD 10] := by
  obtain ⟨H,he,hH⟩ := exact_unit hj
  let m := e + period (j+1)
  have hm : j+1 ≤ m := (P_ge _).trans (Nat.le_add_left _ _)
  have h2 : (2:ℤ) ∣ 2^(m-j) := dvd_pow_self _ (by omega)
  have hH' : ¬5 ∣ H := fun h => (by decide : ¬(5:ℤ) ∣ 3) (hH.dvd_iff.mp h)
  refine ⟨2^(m-j)*H,dvd_mul_of_dvd_left h2 _,unit_mul (unit_two _) hH',?_,fun d => ?_⟩
  · have hp : (2:ℕ)^period (j+1) ≡ 1 [MOD 5] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact ((period_iff (Nat.succ_pos j) _).mpr (dvd_refl _)).of_dvd
        (dvd_pow_self _ (Nat.succ_ne_zero _))
    have ht : (2:ℕ)^(m-j) ≡ modPower 1 ((e:ℤ)-j) [MOD 5] := by
      have hh : ((m-j:ℕ):ℤ) = ((e:ℤ)-j) + (period (j+1):ℤ) := by
        rw [Int.natCast_sub (by omega)]
        unfold m
        push_cast
        ring
      rw [Nat.ModEq,← pow_one (5:ℕ),← modPower_nat,hh,modPower_add,modPower_nat,pow_one,
        show (2:ℕ)^period (j+1)%5 = 1 from hp,mul_one]
    rw [mul_comm (3:ℤ)]
    apply Int.ModEq.mul _ hH
    simpa using Int.natCast_modEq_iff.mpr ht
  have hh := upper_congr (w := 1) hj hm he d 0
  simp only [sub_zero,pow_one] at hh
  have h₀ := upper_R j e 0
  simp only [mul_zero,add_zero] at h₀
  exact ((upper_R j e d).trans hh).trans (h₀.symm.add_right _)

/-- Each digit of the forced parity arises for a unique lift, and
digits of the other parity never arise. -/
theorem lifts (hj : 0 < j) (e z : ℕ) (hz : z < 10) :
    (∃! d : ℕ, d < 5 ∧ digit (R (j+1) (e+period j*d)) j = z) ↔
      z % 2 = digit (R (j+1) e) j % 2 := by
  obtain ⟨D,h₂,h₅,_,hD⟩ := stride hj e
  obtain ⟨L,_,hL⟩ := inverse h₅ 1 (by decide)
  let V := (digit (R (j+1) e) j : ℤ)
  have hc : z % 2 = digit (R (j+1) e) j % 2 ↔ (2:ℤ)^1 ∣ (z:ℤ)-V := by
    rw [pow_one,← Int.modEq_iff_dvd]
    exact ⟨fun h => Int.natCast_modEq_iff.mpr (Nat.ModEq.symm h),
      fun h => (Int.natCast_modEq_iff.mp h).symm⟩
  have he (d : ℕ) (hd : d < 5) :
      digit (R (j+1) (e+period j*d)) j = z ↔
        (2:ℤ)^1 ∣ (z:ℤ)-V ∧ d = param 1 L V z := by
    rw [← param_iff (w := 1) (D := D) hd (by simpa) hL,pow_one]
    constructor
    · intro h
      rw [← h]
      exact hD d
    intro h
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.mp ((hD d).trans h.symm))
      (Nat.mod_lt _ (by decide)) hz
  rw [hc]
  constructor
  · rintro ⟨d,⟨hd,h⟩,_⟩
    exact ((he d hd).mp h).1
  intro h
  have hp := param_lt 1 L V z
  exact ⟨_,⟨hp,(he _ hp).mpr ⟨h,rfl⟩⟩,fun d hd => ((he _ hd.1).mp hd.2).2⟩

theorem two_lifts (hj : 0 < j) (e : ℕ) :
    ∃ d d' : ℕ, d < 5 ∧ d' < 5 ∧ d ≠ d' ∧
      digit (R (j+1) (e+period j*d)) j < 5 ∧
      digit (R (j+1) (e+period j*d')) j < 5 := by
  let z := digit (R (j+1) e) j%2
  have hz : z < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨d,⟨hd,hh⟩,_⟩ := (lifts hj e z (by omega)).mpr (Nat.mod_eq_of_lt hz)
  obtain ⟨d',⟨hd',hh'⟩,_⟩ := (lifts hj e (z+2) (by omega)).mpr
    (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt hz])
  refine ⟨d,d',hd,hd',?_,by omega,by omega⟩
  rintro rfl
  omega

theorem nonzero_lift (hj : 0 < j) (e : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d < 5 ∧ digit (R (j+1) (e+period j*d)) j < 5 := by
  obtain ⟨d,d',hd,hd',hne,h,h'⟩ := two_lifts hj e
  by_cases h₀ : d = 0
  · exact ⟨d',by omega,hd',h'⟩
  exact ⟨d,by omega,hd,h⟩

end EvenPowerDigits.Search
