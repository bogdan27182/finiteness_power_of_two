module

public import EvenPowerDigits.Dimension.Decimal
public import EvenPowerDigits.Residues
public import EvenPowerDigits.Lifting
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section


/-! The period and ceiling formulations of Section 2, including real cutoffs. -/

namespace EvenPowerDigits

open Finset Lift

theorem period_ending {j W : ℕ} (hj : 1 ≤ j) (hW : W < 10^j) :
    ((∃ m ≥ j, 2^m % 10^j = W) ↔ 2^j ∣ W ∧ ¬ 5 ∣ W) ∧
    (2^j ∣ W ∧ ¬ 5 ∣ W → ∃! c : Fin (period j),
      ∀ m ≥ j, 2^m % 10^j = W ↔ m ≡ c.val [MOD period j]) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change _ ∧ (_ → ∃! c : Fin (4*5^s),
    ∀ m ≥ s+1, 2^m % 10^(s+1) = W ↔ m ≡ c.val [MOD 4*5^s])
  constructor
  · constructor
    · rintro ⟨m,hm,rfl⟩
      exact ending_factors _ m hm
    intro h
    obtain ⟨i,hi,_⟩ := (ending_iff s W hW).mpr h
    exact ⟨_,Nat.le_add_right _ _,hi⟩
  intro h
  obtain ⟨i,hi,_⟩ := (ending_iff s W hW).mpr h
  let a := s+1+i.val
  let P := 4*5^s
  have ha : s+1 ≤ a := Nat.le_add_right _ _
  have hp : 0 < P := by unfold P;positivity
  refine ⟨⟨a%P,Nat.mod_lt _ hp⟩,?_,?_⟩
  · intro m hm
    rw [← hi,endings _ _ _ hm ha]
    exact ⟨fun h => h.trans (Nat.mod_modEq _ _).symm,fun h => h.trans (Nat.mod_modEq _ _)⟩
  intro c hc
  have he : a % P = c.val % P := (hc a ha).mp hi
  rw [Nat.mod_eq_of_lt c.isLt] at he
  exact Fin.ext he.symm

theorem ceil_period (N P : ℕ) (hp : 0 < P) : (N+1) ⌈/⌉ P = N/P+1 := by
  rw [Nat.ceilDiv_eq_add_pred_div,show N+1+P-1=N+P by omega,Nat.add_div_right _ hp]

theorem reduction_nat {j : ℕ} (hj : 1 ≤ j) (K N : ℕ) :
    ((range (N+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card ≤
      j + (admissibleWords j K).card * ((N+1) ⌈/⌉ period j) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [← powerCount_succ,ceil_period _ _ (by unfold period;positivity)]
  exact one_block_count s K N

/-- Lemma 2.2, with the displayed ceiling for an arbitrary real cutoff N. -/
theorem reduction {j : ℕ} (hj : 1 ≤ j) (K : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    ((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card ≤
      j + (admissibleWords j K).card * ⌈(N+1) / period j⌉₊ := by
  have hp : 0 < period j := by unfold period;positivity
  refine (reduction_nat hj K ⌊N⌋₊).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((ceilDiv_le_iff_le_mul hp).mpr ?_)) _)
  have he := (div_le_iff₀' (by exact_mod_cast hp : (0:ℝ) < period j)).mp
    (Nat.le_ceil ((N+1) / period j))
  exact_mod_cast (add_le_add_left (Nat.floor_le hN) (1:ℝ)).trans he

theorem reduction_zero (j : ℕ) :
    ((admissibleWords j 0).card:ℝ) = f j 0 ∧ (f j 0:ℝ) ≤ Dim.five.M j := by
  rw [← exceptional_zero_residue,no_exceptions,← Dim.five_F]
  exact ⟨by rw [Dim.five_F,f_eq_card,Int.cast_natCast],Dim.five.F_le _ _⟩

theorem mean_f (j : ℕ) :
    (∑ u ∈ range (2^j), (f j u:ℝ)) / (2:ℝ)^j = (5/2)^j := by
  rw [← Int.cast_sum,sum_f,div_pow]
  push_cast
  rfl

theorem length_zero : words 0 = {0} ∧ ∀ u, f 0 u = 1 := by
  simp [words,f,wordSum,hit]

end EvenPowerDigits
