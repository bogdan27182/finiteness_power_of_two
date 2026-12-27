module

public import EvenPowerDigits.Transfer

@[expose] public section


/-! Uniform exceptional-digit estimates. Repeating positions lets us code
any nonempty set of at most K positions by a list of exactly K positions.
Thus the loss is at most 1+j^K, uniformly in K. -/

namespace EvenPowerDigits

open Finset

noncomputable def exceptional (j : ℕ) (u : ℤ) (K : ℕ) : Finset ℕ :=
  (range (10^j)).filter fun w => (2:ℤ)^j ∣ (w:ℤ) - u ∧ (largePositions w).ncard ≤ K

theorem exceptional_zero_residue (j K : ℕ) :
    exceptional j 0 K = admissibleWords j K := by
  ext w
  simp [exceptional,admissibleWords]
  intros
  norm_cast

theorem no_exceptions (j : ℕ) (u : ℤ) : exceptional j u 0 = fiber j u := by
  ext w
  simp only [exceptional, fiber, words, mem_filter, mem_range, Nat.le_zero,
    Set.ncard_eq_zero (finite_largePositions w)]
  constructor
  · rintro ⟨hl,hd,h⟩
    refine ⟨⟨hl,fun i _ => ?_⟩,hd⟩
    by_contra! h'
    have hm : i ∈ largePositions w := h'
    rw [h] at hm
    exact hm
  · rintro ⟨⟨hl,h⟩,hd⟩
    refine ⟨hl,hd,Set.eq_empty_of_forall_notMem fun i hi => ?_⟩
    change 5 ≤ digit w i at hi
    by_cases hij : i < j
    · exact hi.not_gt (h i hij)
    have hw := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (not_lt.mp hij))
    simp [digit,Nat.div_eq_of_lt hw] at hi

private def patterns (S : Finset ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => {∅}
  | K+1 => S.biUnion fun i => (patterns S K).image (insert i)

private theorem patterns_card (S : Finset ℕ) (K : ℕ) : (patterns S K).card ≤ S.card^K := by
  induction K with
  | zero => simp [patterns]
  | succ k ih =>
    rw [patterns]
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => S.card^k)
      fun _ _ => card_image_le.trans ih).trans ?_)
    simp [pow_succ']

private theorem patterns_mem {S T : Finset ℕ} (ht : T ⊆ S) (hne : T.Nonempty)
    {K : ℕ} (hk : T.card ≤ K) : T ∈ patterns S K := by
  induction K generalizing T with
  | zero => exact False.elim ((card_pos.mpr hne).not_ge hk)
  | succ k ih =>
    obtain ⟨i,hi⟩ := hne
    rw [patterns]
    refine mem_biUnion.mpr ⟨i,ht hi,mem_image.mpr ?_⟩
    by_cases hs : T.card ≤ k
    · exact ⟨T,ih ht ⟨i,hi⟩ hs,insert_eq_of_mem hi⟩
    refine ⟨T.erase i,?_,insert_erase hi⟩
    have hc : (T.erase i).card = k := by rw [card_erase_of_mem hi]; omega
    cases k with
    | zero => simp [patterns,card_eq_zero.mp hc]
    | succ k => exact ih ((erase_subset i T).trans ht) (card_pos.mp (by omega)) hc.le

theorem exceptional_le (j : ℕ) (u : ℤ) (K : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ a : ℤ, (f j a : ℝ) ≤ B) :
    ((exceptional j u K).card : ℝ) ≤ (1 + (j:ℝ)^K) * B := by
  classical
  let M := insert ∅ (patterns (range j) K)
  let A (T : Finset ℕ) := (fiber j (u-shift T)).image fun w => w + shift T
  have hc : exceptional j u K ⊆ M.biUnion A := by
    intro w hw
    obtain ⟨hw,hd,hk⟩ := mem_filter.mp hw
    let T := (range j).filter fun i => 5 ≤ digit w i
    have ht : T.card ≤ K := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard (fun i hi => (mem_filter.mp (show i ∈ T from hi)).2)
        (finite_largePositions w)).trans hk
    have hm : T ∈ M := by
      by_cases h : T.Nonempty
      · exact mem_insert_of_mem (patterns_mem (filter_subset _ _) h ht)
      · rw [not_nonempty_iff_eq_empty.mp h]
        exact mem_insert_self _ _
    obtain ⟨hle,he⟩ := digit_sub_shift (x := w) (T := T) (fun _ hi => (mem_filter.mp hi).2)
    refine mem_biUnion.mpr ⟨T,hm,mem_image.mpr ⟨w - shift T,?_,Nat.sub_add_cancel hle⟩⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hw)),fun i hi => ?_⟩,?_⟩
    · rw [he]
      have h10 : digit w i < 10 := Nat.mod_lt _ (by decide)
      simp only [T,mem_filter,hi,true_and]
      split <;> omega
    · rw [Nat.cast_sub hle, sub_sub_sub_cancel_right]
      exact hd
  calc
    _ ≤ ∑ T ∈ M, ((A T).card : ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ ∑ _T ∈ M, B := by
      apply sum_le_sum
      intro T _
      have h := hu (u-shift T)
      rw [f_eq_card, Int.cast_natCast] at h
      exact (Nat.cast_le.mpr card_image_le).trans h
    _ = (M.card : ℝ) * B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hb
      have hh := (card_insert_le ∅ (patterns (range j) K)).trans
        (Nat.add_le_add_right (patterns_card (range j) K) 1)
      rw [card_range,add_comm] at hh
      exact_mod_cast hh

/-- The shift by one is exactly the doubling identity and includes m=0. -/
theorem powerCount_succ (K N : ℕ) :
    powerCount K (N+1) =
    ((range (N+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card := by
  symm
  unfold powerCount
  refine card_bij (fun m _ => m+1) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hk⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hm))⟩,
      (power_digit_bound_iff m K).mpr hk⟩
  · intro a _ b _ he
    exact Nat.succ.inj he
  · intro n hn
    obtain ⟨hn,hk⟩ := mem_filter.mp hn
    obtain ⟨hpos,hN⟩ := mem_Icc.mp hn
    cases n with
    | zero => omega
    | succ m =>
      exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),
        (power_digit_bound_iff m K).mp hk⟩,rfl⟩

end EvenPowerDigits
