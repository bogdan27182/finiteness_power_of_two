import EvenPowerDigits.Tables.Nodes

/-! CRT representatives in Sections 7 and 8. Working in the unit group
of ZMod (5^j) gives a meaning to the negative exponents in the search
even when e is much smaller than the number of digits tested. -/

namespace EvenPowerDigits.Search

open Lift

variable {j k e x : ℕ}

theorem R_lt (j e : ℕ) : R j e < 10^j := Nat.mod_lt _ (by positivity)

theorem R_dvd (j e : ℕ) : 2^j ∣ R j e :=
  (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) j)).mpr
    (pow_dvd_pow _ ((P_ge _).trans (Nat.le_add_left _ _)))

theorem R_five (hj : 0 < j) (e : ℕ) : R j e ≡ 2^e [MOD 5^j] := by
  apply ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) j)).trans
  have hp : (2:ℕ)^period j ≡ 1 [MOD 5^j] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (period_iff hj _).mpr (dvd_refl _)
  rw [pow_add]
  simpa using hp.mul_left (2^e)

theorem R_unique (hj : 0 < j) (hx : x < 10^j) (h₂ : 2^j ∣ x)
    (h₅ : x ≡ 2^e [MOD 5^j]) : x = R j e := by
  refine Nat.ModEq.eq_of_lt_of_lt ?_ hx (R_lt j e)
  rw [show (10:ℕ) = 2*5 by decide,mul_pow,← Nat.modEq_and_modEq_iff_modEq_mul
    (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)]
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr h₂).trans
    (Nat.modEq_zero_iff_dvd.mpr (R_dvd _ _)).symm,h₅.trans (R_five hj _).symm⟩

def two (j : ℕ) := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 5).pow_right j)

def modPower (j : ℕ) (z : ℤ) := ((two j ^ z : (ZMod (5^j))ˣ) : ZMod (5^j)).val

theorem modPower_lt (j : ℕ) (z : ℤ) : modPower j z < 5^j := ZMod.val_lt _

theorem modPower_nat (j e : ℕ) : modPower j e = 2^e % 5^j := by
  rw [modPower,zpow_natCast,Units.val_pow_eq_pow_val,two,ZMod.coe_unitOfCoprime,
    ← Nat.cast_pow,ZMod.val_natCast]

theorem modPower_add (j : ℕ) (x y : ℤ) :
    modPower j (x+y) = modPower j x * modPower j y % 5^j := by
  rw [← ZMod.val_natCast (5^j),Nat.cast_mul]
  simp only [modPower,ZMod.natCast_zmod_val,zpow_add,Units.val_mul]

theorem modPower_down {k : ℕ} (hj : j ≤ k) (z : ℤ) :
    modPower k z % 5^j = modPower j z := by
  let f := ZMod.castHom (pow_dvd_pow 5 hj) (ZMod (5^j))
  let g := Units.map f.toMonoidHom
  have hg : g (two k) = two j := by
    apply Units.ext
    rw [show g = Units.map f.toMonoidHom from rfl,Units.coe_map]
    simp only [two,ZMod.coe_unitOfCoprime]
    exact map_natCast f 2
  rw [← ZMod.val_natCast (5^j)]
  apply congrArg ZMod.val
  change (((two k ^ z : (ZMod (5^k))ˣ) : ZMod (5^k)).val : ZMod (5^j)) = ↑(two j ^ z)
  rw [← ZMod.cast_eq_val,← ZMod.castHom_apply (h := pow_dvd_pow 5 hj)]
  change (g (two k ^ z) : ZMod (5^j)) = ↑(two j ^ z)
  rw [map_zpow,hg]

/-- Equation (CRT) of Section 7, with the exponent computed in ℤ. -/
theorem crt (hj : 0 < j) (e : ℕ) :
    R j e = 2^j * modPower j ((e : ℤ)-j) := by
  symm
  apply R_unique hj
  · have := Nat.mul_lt_mul_of_pos_left (modPower_lt j ((e : ℤ)-j)) (by positivity : 0 < 2^j)
    rwa [← mul_pow] at this
  · exact dvd_mul_right _ _
  rw [Nat.ModEq,← modPower_nat,← Nat.mod_mul_mod]
  rw [← modPower_nat,← modPower_add,add_sub_cancel]

theorem R_digit_top (j e : ℕ) :
    digit (R (j+1) e) j = R (j+1) e / 10^j := by
  have h := R_lt (j+1) e
  rw [pow_succ'] at h
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h)

/-- The integer form of the test with threshold 5^(j+1)/2. -/
theorem tree_test (j e : ℕ) :
    digit (R (j+1) e) j < 5 ↔ 2 * modPower (j+1) ((e : ℤ)-(j+1:ℕ)) < 5^(j+1) := by
  rw [R_digit_top,Nat.div_lt_iff_lt_mul (by positivity),crt (Nat.succ_pos _),
    show (10:ℕ) = 2*5 by decide,mul_pow,pow_succ,pow_succ' 5, mul_assoc]
  rw [mul_left_comm 5, Nat.mul_lt_mul_left (by positivity)]

/-- The state before testing the digit at index j. -/
def carry (j e : ℕ) := modPower 81 ((e : ℤ)-(j+1:ℕ))

theorem carry_root : carry 0 0 = modPower 81 (-1) := by simp [carry]

theorem carry_step (hj : j ≤ 80) (e t : ℕ) :
    let V := carry j e * (2^t % 5^81) % 5^81
    (digit (R (j+1) (e+t)) j < 5 ↔ 2 * (V % 5^(j+1)) < 5^(j+1)) ∧
    carry (j+1) (e+t) = modPower 81 (-1) * V % 5^81 := by
  dsimp only [carry]
  rw [← modPower_nat 81 t,← modPower_add,modPower_down (show j+1 ≤ 81 by omega),
    ← modPower_add,tree_test]
  push_cast
  ring_nf
  simp

theorem multiplier_step (hj : 0 < j) :
    2^period (j+1) % 5^81 = (2^period j % 5^81)^5 % 5^81 := by
  rw [P_next hj,pow_mul,Nat.pow_mod]

theorem first_example : R 2 1 = 52 ∧ R 2 5 = 32 := by decide +kernel

end EvenPowerDigits.Search
