import EvenPowerDigits.Search.Stride

namespace EvenPowerDigits.Search

open Lift

theorem next_before {e i d b : ℕ} (hd : 0 < d) (hb : b ≤ e)
    (hbad : 5 ≤ digit (R (b+1) e) b)
    (h : admissible (2^(e+4*5^i*d))) : i < b := by
  by_contra! hi
  have hm : b+1 ≤ e+4*5^i*d := Nat.lt_of_le_of_lt hb (Nat.lt_add_of_pos_right (by positivity))
  have hc : e+4*5^i*d ≡ e [MOD period (b+1)] := by
    refine Nat.ModEq.of_dvd (show period (b+1) ∣ 4*5^i from
      Nat.mul_dvd_mul_left 4 (pow_dvd_pow _ hi)) ?_
    simp [Nat.ModEq]
  rw [← R_of_congr (Nat.succ_pos _) hm hc,digit,pow_succ,
    Nat.mod_mul_right_div_self,Nat.mod_mod] at hbad
  exact hbad.not_gt (h b)

/-- A successful 80-digit test forces the unique compatible node at every
positive level. The same proof applies to any terminating depth. -/
theorem follow {m N j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) (hm : k ≤ m)
    (hN : m ≤ N) (hp : passesLow k (2^m)) :
    ∃! e, Node N j e ∧ m ≡ e [MOD period j] := by
  have hc : m ≡ m%period j [MOD period j] := (Nat.mod_modEq _ _).symm
  have he : Node N j (m%period j) := by
    refine ⟨Nat.mod_lt _ (P_pos _),(Nat.mod_le _ _).trans hN,(hp.take hjk).congr ?_⟩
    rw [← R_of_congr hj (hjk.trans hm) hc]
    exact (Nat.mod_modEq _ _).symm
  refine ⟨_,⟨he,hc⟩,fun e hn => ?_⟩
  exact Nat.ModEq.eq_of_lt_of_lt (hn.2.symm.trans hc) hn.1.range he.range

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem direct320 (m : ℕ) (hm : m < 320) :
    admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  have hx : 2^m < 10^97 := (Nat.pow_le_pow_right (by decide : 0 < 2) hm.le).trans_lt (by decide)
  rw [← low_iff hx,← bad_iff]
  have h : ∀ i : Fin 320, bad 97 (2^i.val) = false ↔
      i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 10 := by decide +kernel
  exact h ⟨m,hm⟩

theorem long_enough (m : ℕ) (hm : 320 ≤ m) : 10^80 < 2^m :=
  lt_of_lt_of_le (by decide : 10^80 < 2^320) (Nat.pow_le_pow_right (by decide) hm)

end EvenPowerDigits.Search
