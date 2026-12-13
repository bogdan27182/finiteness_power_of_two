import EvenPowerDigits.Search.Bounded

namespace EvenPowerDigits.Search


theorem passesLow.fraction {x j : ℕ} (hx : passesLow j x) :
    9 * (x % 10^j) + 4 ≤ 4 * 10^j := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    have hd := hx j (Nat.lt_succ_self _)
    have ih := ih (hx.take (Nat.le_succ j))
    have hu := Nat.mul_le_mul_left (10^j) (show digit x j ≤ 4 from Nat.le_of_lt_succ hd)
    have he : x % 10^(j+1) = x % 10^j + 10^j * digit x j := by
      nth_rw 1 [← Nat.mod_add_div (x % 10^(j+1)) (10^j)]
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ j)),pow_succ,
        Nat.mod_mul_right_div_self]
      rfl
    rw [he,pow_succ]
    omega

end EvenPowerDigits.Search
