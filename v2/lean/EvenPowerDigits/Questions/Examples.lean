import EvenPowerDigits.Search.Direct

/-! The two 40-digit examples in Section 9. -/

namespace EvenPowerDigits.Questions

open Finset Lift Search

def exampleEnding (m d : ℕ) : Prop :=
  m < period 26 ∧ 2^m % 10^40 ∈ words 40 ∧
  (2^m % 10^40) / 10^26 = 32110321314234 ∧ digit (2^m) 40 = d

theorem example_of_power (m d : ℕ) (hm : m < period 26)
    (ht : bad 40 (power 2 61 m) = false ∧
      (power 2 61 m % 10^40) / 10^26 = 32110321314234 ∧ digit (power 2 61 m) 40 = d) :
    exampleEnding m d := by
  have hp := power_congr 2 61 m (hm.trans_le (by decide))
  have hl := hp.of_dvd (by decide : 10^40 ∣ modulus)
  have he : 2^m % 10^40 = power 2 61 m % 10^40 := hl.symm
  have hc : passesLow 40 (2^m % 10^40) := (bad_iff.mp ht.1).congr
    (hl.trans (Nat.mod_modEq _ _).symm)
  refine ⟨hm,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    fun i hi => hc i (mem_range.mp hi)⟩,by rw [he]; exact ht.2.1,?_⟩
  have hh : power 2 61 m % (10^40*10) = 2^m % (10^40*10) :=
    hp.of_dvd (by decide : 10^40*10 ∣ modulus)
  rw [← ht.2.2,digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,hh]

theorem continuation_examples :
    28716527684727549 ≡ 139961797405090049 [MOD 20] ∧
    exampleEnding 28716527684727549 0 ∧ exampleEnding 139961797405090049 8 := by
  exact ⟨by decide,example_of_power _ _ (by decide) (by decide +kernel),
    example_of_power _ _ (by decide) (by decide +kernel)⟩

end EvenPowerDigits.Questions
