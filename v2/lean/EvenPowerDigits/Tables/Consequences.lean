import EvenPowerDigits.Tables.Rows
import EvenPowerDigits.Search.Direct
import EvenPowerDigits.Search.Traversal
import EvenPowerDigits.Statements.Decimal

namespace EvenPowerDigits.Search.Table


open Finset Statements

variable {N n j c m d k a : ℕ}

namespace Row

/-- An empty level excludes even the low-digit test. A class can have
many exponents, so we apply the level count to its least representative. -/
theorem excludes (h : Row N n j c m d) (hj : j < k) (hk : k ≤ 80)
    (ha : k ≤ a) (hN : a ≤ N) : ¬ passesLow k (2^a) := by
  intro hp
  have hzero := h.later k hj hk
  rw [count, if_neg (by omega)] at hzero
  obtain ⟨e, ⟨he,_⟩,_⟩ := follow (by omega : 0 < k) le_rfl ha hN hp
  exact (card_pos.mpr ⟨e,mem_nodes.mpr he⟩).ne' hzero

/-- The depth bound is sharp as a test of the actual powers when the
displayed representative has at least as many exponent steps as digits. -/
theorem sharp (h : Row N n j c m d) (hj : 0 < j) (hj' : j < 80) (hm : j ≤ m) :
    (m ≤ N ∧ passesLow j (2^m) ∧ digit (2^m) j = d) ∧
    ∀ a, j < a → a ≤ N → ∃ i ≤ j, 5 ≤ digit (2^a) i := by
  have he := R_of_congr hj hm (Nat.ModEq.refl _)
  refine ⟨⟨h.witness.cap, h.witness.good.congr ?_, h.next_digit⟩, ?_⟩
  · rw [← he]
    exact Nat.mod_modEq _ _
  intro a ha hN
  by_contra! hpass
  exact h.excludes (Nat.lt_succ_self j) hj' ha hN (fun i hi => hpass i (by omega))

theorem shifted (h : Row N n j c m d) (hj : j < 80) (ha : a ≤ N) :
    admissible (2^a) ↔ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 5 ∨ a = 10 := by
  by_cases hs : a < 80
  · exact small a hs
  exact ⟨fun hp => (h.excludes hj le_rfl (by omega) ha (fun i _ => hp i)).elim, by omega⟩

theorem unshifted (h : Row N n j c m d) (hj : j < 80) (ha : 1 ≤ a) (hN : a ≤ N+1) :
    (∀ x ∈ (10:ℕ).digits (2^a), Even x) ↔ a ∈ ({1,2,3,6,11} : Finset ℕ) := by
  have he := even_list (h.shifted hj (show a-1 ≤ N by omega))
  rw [Nat.sub_add_cancel ha] at he
  simp only [every_even,he,mem_insert,mem_singleton]

theorem odd (h : Row N n j c m d) (hj : j < 80) (ha : 11 < a) (hN : a ≤ N+1) :
    ∃ x ∈ (10:ℕ).digits (2^a), Odd x := by
  by_contra! he
  simp only [Nat.not_odd_iff_even] at he
  have hm := (h.unshifted hj (by omega) hN).mp he
  simp only [mem_insert,mem_singleton] at hm
  omega

end Row

end EvenPowerDigits.Search.Table
