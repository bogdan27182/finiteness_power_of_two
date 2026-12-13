import EvenPowerDigits.Search.Recipes
import EvenPowerDigits.Tables.Rows

namespace EvenPowerDigits.Search.Recipes


open Finset Lift Table

variable {N j e H w : ℕ} {a : Rule} {code : ℕ → ℕ → ℕ}

theorem Correct.count_eq (ha : Correct a code) (N : ℕ) (hj : j ≤ 80) :
    (a.level allExponents N j).card = count N j := by
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · simp [Rule.level,Rule.frontier,count]
  rw [ha.level_eq _ hj' hj,count,if_neg hj'.ne']

theorem Correct.agreement (ha : Correct a code) (hN : 2 ≤ N) (hn : N ≤ 10^21) (hj : j ≤ 80) :
    (histogram N)[j]? = some (a.level allExponents N j).card := by
  rw [ha.count_eq _ hj,histogram_spec hN hn hj]

/-- Every depth in the 5^81 traversal has the count computed by the
separate traversal with the affine phase. No numerical hypothesis. -/
theorem full_search (hN : 2 ≤ N) (hn : N ≤ 10^21) (hj : j ≤ 80) :
    (histogram N)[j]? = some (fivePower.level allExponents N j).card :=
  fivePower_ok.agreement hN hn hj

theorem Correct.same {b : Rule} {other : ℕ → ℕ → ℕ} (ha : Correct a code)
    (hb : Correct b other) {allow : ℕ → Bool} (hw : Hereditary allow) (N : ℕ) (hj : j ≤ 80) :
    a.level allow N j = b.level allow N j := by
  ext e
  rw [ha.level hw hj,hb.level hw hj]

theorem same_states (N H : ℕ) (hj : j ≤ 80) :
    direct.level (sparse H) N j = siblings.level (sparse H) N j ∧
    direct.level (sparse H) N j = decimal.level (sparse H) N j ∧
    direct.level (sparse H) N j = fivePower.level (sparse H) N j :=
  ⟨direct_ok.same siblings_ok (sparse_allowed _) _ hj,
    direct_ok.same decimal_ok (sparse_allowed _) _ hj,
    direct_ok.same fivePower_ok (sparse_allowed _) _ hj⟩

theorem self_ending {m : ℕ} (hm : 0 < m) : R m m = 2^m := by
  rw [← R_of_congr hm le_rfl (Nat.ModEq.refl _)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_left (by decide : 2 < 10) hm.ne')

theorem self_period {m : ℕ} (hm : 0 < m) : m < period m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have : j < 5^j := Nat.lt_pow_self (by decide)
  rw [period,Nat.succ_sub_one]
  omega

end EvenPowerDigits.Search.Recipes
