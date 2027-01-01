module

public import x_v4

@[expose] public section


/-! Removing exceptional decimal digits simultaneously on any finite set of positions. -/

namespace EvenPowerDigits

open Finset

/-- Subtract five at one large digit. All other decimal digits stay fixed. -/
theorem digit_sub_five {x i : ℕ} (h : 5 ≤ digit x i) (j : ℕ) :
    digit (x - 5 * 10^i) j = if j = i then digit x i - 5 else digit x j := by
  unfold digit at *
  have hle := Nat.mul_le_of_le_div _ 5 x (h.trans (Nat.mod_le _ _))
  split
  · subst j
    rw [mul_comm 5, Nat.sub_mul_div]
    generalize x / 10^i = a at h ⊢
    omega
  · rename_i hne
    rcases lt_or_gt_of_ne hne with hj | hj
    · have hd : 10^j * 10 ∣ 5 * 10^i := by
        rw [← pow_succ]
        exact dvd_mul_of_dvd_right (pow_dvd_pow 10 hj) 5
      have hmod : x - 5 * 10^i ≡ x [MOD 10^j * 10] := by
        have h0 := Nat.modEq_zero_iff_dvd.mpr hd
        simpa [Nat.sub_add_cancel hle] using (h0.add_left (x - 5 * 10^i)).symm
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x,
        show (x - 5 * 10^i) % (10^j * 10) = x % (10^j * 10) from hmod]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hj)
      rw [pow_add, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, mul_comm 5, Nat.sub_mul_div]
      rw [show (x / 10^i - 5) / 10 = x / 10^i / 10 by generalize x / 10^i = a at h ⊢; omega]

def shift (T : Finset ℕ) : ℕ := ∑ i ∈ T, 5 * 10^i

/-- The mask never exceeds the number, even when it includes the leading digit. -/
theorem digit_sub_shift {x : ℕ} {T : Finset ℕ} (h : ∀ i ∈ T, 5 ≤ digit x i) :
    shift T ≤ x ∧ ∀ j, digit (x - shift T) j =
      if j ∈ T then digit x j - 5 else digit x j := by
  induction T using Finset.induction_on with
  | empty => simp [shift]
  | @insert i T hi ih =>
    obtain ⟨hle, he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hg : 5 ≤ digit (x - shift T) i := by
      rw [he, if_neg hi]
      exact h i (mem_insert_self _ _)
    have h5 := Nat.mul_le_of_le_div _ 5 (x - shift T) (hg.trans (Nat.mod_le _ _))
    rw [show shift (insert i T) = shift T + 5 * 10^i by
      unfold shift; rw [sum_insert hi, add_comm]]
    refine ⟨by omega, ?_⟩
    intro j
    rw [← Nat.sub_sub, digit_sub_five hg, he, he]
    by_cases hj : j = i <;> simp [hj, hi]

/-- At each step we may insert one position, or keep the current subset. -/
def masks (S : Finset ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | K+1 => masks S K ∪ S.biUnion (fun i => (masks S K).image (insert i))

theorem mem_masks {T S : Finset ℕ} (h : T ⊆ S) {K : ℕ} (hk : T.card ≤ K) :
    T ∈ masks S K := by
  induction K generalizing T with
  | zero =>
    have ht := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [masks, ht]
  | succ k ih =>
    rw [masks, mem_union]
    by_cases ht : T.card ≤ k
    · exact Or.inl (ih h ht)
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T.card)
    refine Or.inr (mem_biUnion.mpr ⟨i, h hi, mem_image.mpr ⟨T.erase i,
      ih ((erase_subset i T).trans h) ?_, insert_erase hi⟩⟩)
    rw [card_erase_of_mem hi]
    omega

theorem card_masks (S : Finset ℕ) (K : ℕ) : (masks S K).card ≤ (S.card + 1)^K := by
  induction K with
  | zero => simp [masks]
  | succ k ih =>
    rw [masks]
    refine (card_union_le _ _).trans (Nat.add_le_add ih (card_biUnion_le.trans
      (sum_le_sum (g := fun _ => (S.card + 1)^k) (fun _ _ => card_image_le.trans ih))) |>.trans ?_)
    simp only [sum_const, smul_eq_mul, pow_succ]
    exact le_of_eq (by ring)

/-- Half-open interval between successive powers of five. -/
def window (l : ℕ) := Ico (5^l) (5^(l+1) : ℕ)

/-- Euclidean division gives the digits of the least nonnegative residue
also for negative shifts and for shifts exceeding the power. -/
def passes (S : Finset ℕ) (x : ℤ) : Prop :=
  ∀ i ∈ S, x / (10:ℤ)^i % 10 < 5

noncomputable def tested (l : ℕ) (S : Finset ℕ) (τ : ℤ) : Finset ℕ := by
  classical
  exact (window l).filter (fun m => passes S ((2:ℤ)^m - τ))

noncomputable def good (K l : ℕ) :=
  (window l).filter fun m => (largePositions (2^m)).ncard ≤ K

theorem passes_nat (S : Finset ℕ) (x : ℕ) :
    passes S (x : ℤ) ↔ ∀ i ∈ S, digit x i < 5 := by
  unfold passes digit
  constructor <;> intro h i hi <;> have hh := h i hi <;> exact_mod_cast hh

theorem good_subset (K l : ℕ) (S : Finset ℕ) :
    good K l ⊆ (masks S K).biUnion (fun T => tested l S (shift T)) := by
  classical
  intro m hm
  obtain ⟨hw,hk⟩ := mem_filter.mp hm
  let T := S.filter fun i => 5 ≤ digit (2^m) i
  have ht : T.card ≤ K := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun i hi => (mem_filter.mp (show i ∈ T from hi)).2)
      (finite_largePositions (2^m))).trans hk
  obtain ⟨hle, he⟩ := digit_sub_shift (x := 2^m) (T := T) (fun _ hi => (mem_filter.mp hi).2)
  refine mem_biUnion.mpr ⟨T, mem_masks (filter_subset _ _) ht, mem_filter.mpr ⟨hw, ?_⟩⟩
  rw [show (2 : ℤ) = ↑(2 : ℕ) from rfl, ← Int.natCast_pow, ← Int.natCast_sub hle, passes_nat]
  intro i hi
  rw [he]
  have h10 : digit (2^m) i < 10 := Nat.mod_lt _ (by decide)
  simp only [T, mem_filter, hi, true_and]
  split <;> omega

/-- Uniform shifted estimates cost a factor polynomial in the number
of positions. No independence of digit positions is assumed. -/
theorem good_le (K l : ℕ) (S : Finset ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ τ : ℤ, ((tested l S τ).card : ℝ) ≤ B) :
    ((good K l).card : ℝ) ≤ ((S.card : ℝ) + 1)^K * B := by
  have h := (card_le_card (good_subset K l S)).trans card_biUnion_le
  calc
    _ ≤ ∑ T ∈ masks S K, ((tested l S (shift T)).card : ℝ) := by exact_mod_cast h
    _ ≤ ∑ _T ∈ masks S K, B := sum_le_sum (fun _ _ => hu _)
    _ = ((masks S K).card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_masks S K) hb

end EvenPowerDigits
