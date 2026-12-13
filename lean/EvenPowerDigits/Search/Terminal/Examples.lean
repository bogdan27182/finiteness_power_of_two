import EvenPowerDigits.Tables.Rows

namespace EvenPowerDigits.Search.Terminal


open Table Lift

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem sample21_second : Node (10^21) 70 983677039931699884989 ∧
    digit (2^983677039931699884989) 70 = 5 := by
  apply witness <;> decide +kernel

theorem witness_low {N j e : ℕ} (hj : 0 < j) (he : j ≤ e) (h : Node N j e) :
    passesLow j (2^e) := by
  apply h.good.congr
  rw [← R_of_congr hj he (Nat.ModEq.refl _)]
  exact Nat.mod_modEq _ _

theorem two_examples :
    (passesLow 70 (2^204202333085976046065) ∧ digit (2^204202333085976046065) 70 = 9) ∧
    (passesLow 70 (2^983677039931699884989) ∧ digit (2^983677039931699884989) 70 = 5) :=
  ⟨⟨witness_low (by decide) (by decide) sample21.1,sample21.2⟩,
    ⟨witness_low (by decide) (by decide) sample21_second.1,sample21_second.2⟩⟩

end EvenPowerDigits.Search.Terminal
