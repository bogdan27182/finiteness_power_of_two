import EvenPowerDigits
import EvenPowerDigits.Statements.OneBlock
import EvenPowerDigits.Effective.Results

namespace EvenPowerDigits.Statements

noncomputable section

open Finset
open scoped Pointwise Classical

/-- Relate the zero-padded digit definition to the ordinary, unpadded
decimal expansion. This works for any test that rejects a padding zero. -/
theorem count_positions (p : ℕ → Bool) (hp : p 0 = false) (x : ℕ) :
    {i | p (digit x i)}.Finite ∧
    ((10:ℕ).digits x).countP p = {i | p (digit x i)}.ncard := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx,digit,hp]
    have hx' := Nat.pos_of_ne_zero hx
    obtain ⟨hf,he⟩ := ih (x/10) (Nat.div_lt_self hx' (by decide))
    let S := Nat.succ '' {i | p (digit (x/10) i)}
    have hs : S.Finite := hf.image _
    have hg : {i | p (digit x i)} =
        if p (x%10) then insert 0 S else S := by
      ext i
      cases i with
      | zero => split <;> simp_all [digit,S]
      | succ i =>
        have hd : digit x (i+1) = digit (x/10) i := by
          rw [digit,digit,pow_succ',Nat.div_div_eq_div_mul]
        split <;> simp [hd,S]
    have hn : S.ncard = {i | p (digit (x/10) i)}.ncard :=
      Set.ncard_image_of_injective _ Nat.succ_injective
    rw [hg,Nat.digits_def' (by decide) hx',List.countP_cons,he]
    split
    · exact ⟨hs.insert _,by rw [Set.ncard_insert_of_notMem (by simp [S]) hs,hn]⟩
    exact ⟨hs,by rw [hn,add_zero]⟩

def oddCount (x : ℕ) := ((10:ℕ).digits x).countP (fun d => decide (Odd d))

def largeCount (x : ℕ) := ((10:ℕ).digits x).countP (fun d => decide (5 ≤ d))

theorem odd_eq (x : ℕ) : oddCount x = (oddPositions x).ncard := by
  simpa only [decide_eq_true_eq,oddPositions,oddCount] using
    (count_positions (fun d => decide (Odd d)) (by decide) x).2

theorem large_eq (x : ℕ) : largeCount x = (largePositions x).ncard := by
  simpa only [decide_eq_true_eq,largePositions,largeCount] using
    (count_positions (fun d => decide (5 ≤ d)) (by decide) x).2

theorem doubling (x : ℕ) : oddCount (2*x) = largeCount x := by
  rw [odd_eq,large_eq,doubling_count]

theorem odd_zero (x : ℕ) : oddCount x = 0 ↔ ∀ d ∈ (10:ℕ).digits x, Even d := by
  simp [oddCount,List.countP_eq_zero,Nat.not_odd_iff_even]

theorem every_even (x : ℕ) :
    (∀ d ∈ (10:ℕ).digits x, Even d) ↔ ∀ i, Even (digit x i) := by
  have hf : (oddPositions x).Finite := by
    simpa only [decide_eq_true_eq,oddPositions] using
      (count_positions (fun d => decide (Odd d)) (by decide) x).1
  rw [← odd_zero,odd_eq,Set.ncard_eq_zero hf,Set.eq_empty_iff_forall_notMem]
  simp [oddPositions,Nat.not_odd_iff_even]

def S (K : ℕ) (X : ℝ) :=
  ((Icc 1 ⌊X⌋₊).filter fun n => oddCount (2^n) ≤ K).card

theorem S_eq (K : ℕ) (X : ℝ) : S K X = powerCount K ⌊X⌋₊ := by
  simp only [S,powerCount,odd_eq]

theorem counting_of_bound {a : ℝ} (hb : CountingBound a) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → S K X ≤ C * X^a := by
  simp only [S_eq]
  exact hb K

theorem counting_exact (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    S K X ≤ C * X^(0.55635:ℝ) :=
  counting_of_bound counting K

theorem one_block_exact (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → S K X ≤ C * X^(1-Real.logb 5 2+ε) :=
  counting_of_bound (power_bound hε) K

theorem large_zero (x : ℕ) :
    largeCount x = 0 ↔ ∀ d ∈ (10:ℕ).digits x, d < 5 := by
  simp [largeCount,List.countP_eq_zero]

theorem admissible_digits (x : ℕ) :
    admissible x ↔ ∀ d ∈ (10:ℕ).digits x, d < 5 := by
  rw [← large_zero,large_eq,admissible_iff,Nat.le_zero]

theorem words_exact (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : ℤ,
      (((range (10^j)).filter fun w : ℕ =>
        (w:ℤ) ≡ u [ZMOD 2^j] ∧ largeCount w ≤ K).card : ℝ) ≤
          C * ((5/2:ℝ) * (5:ℝ)^δ)^j := by
  obtain ⟨C,hC,h⟩ := word_bound K hδ
  refine ⟨C,hC,fun j u => ?_⟩
  have he : ((range (10^j)).filter fun w : ℕ => (w:ℤ) ≡ u [ZMOD 2^j] ∧ largeCount w ≤ K) =
      exceptional j u K := by
    refine filter_congr fun w _ => ?_
    rw [large_eq,← Int.modEq_iff_dvd]
    exact and_congr_left' ⟨Int.ModEq.symm,Int.ModEq.symm⟩
  rw [he]
  exact h j u

theorem explicit_exact {N : ℝ} (hn : 5 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => ∀ d ∈ (10:ℕ).digits (2^m), d < 5).card : ℝ) ≤
      11 * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 ∧
    ∀ K : ℕ, (((range (⌊N⌋₊+1)).filter fun m => largeCount (2^m) ≤ K).card : ℝ) ≤
      84 * (Real.logb 5 N + 2)^K * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 := by
  simpa only [← admissible_digits,large_eq] using explicit_bounds hn

theorem S_succ (K : ℕ) {N : ℝ} (hn : 0 ≤ N) :
    S K (N+1) = ((range (⌊N⌋₊+1)).filter fun m => largeCount (2^m) ≤ K).card := by
  simp only [S_eq,Nat.floor_add_one hn,powerCount_succ,large_eq]

theorem S_effective {N : ℝ} (hn : 1 ≤ N) :
    (S 0 (N+1):ℝ) ≤ 10*N^(1-Real.logb 5 2)+1 ∧
    ∀ K, (S K (N+1):ℝ) ≤ 80*(Real.logb 5 N+1)^K*N^(1-Real.logb 5 2)+1 := by
  have hp := zero_le_one.trans hn
  simpa only [S_succ _ hp,large_eq,admissible_iff] using effective_endpoint hn

/-- The example of a carry into the hundreds place and its correction. -/
theorem example_128 :
    2^7 = (128:ℕ) ∧ 2^6 = (64:ℕ) ∧ oddCount 128 = 1 ∧ largeCount 64 = 1 ∧
    64 - shift {1} = 14 ∧ largeCount 14 = 0 := by
  decide +kernel

end
end EvenPowerDigits.Statements
