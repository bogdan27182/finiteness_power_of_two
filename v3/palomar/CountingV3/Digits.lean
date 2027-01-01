module

public import EvenPowerDigits.Statements.OneBlock

@[expose] public section


/-! Digit and carry reductions. A mask uses the index *below* each odd digit.
The units digit is automatically even. -/
namespace CountingV3
noncomputable section
open Finset EvenPowerDigits EvenPowerDigits.Statements
open scoped Classical

-- The digit-count lemma from v2 Statements/Decimal, included locally to
-- avoid importing the unrelated v2 two-block and effective certificates.
/-- Relate the zero-padded digit definition to the ordinary, unpadded
decimal expansion. This works for any test that rejects a padding zero. -/
theorem count_positions (p : ℕ → Bool) (hp : p 0 = false) (x : ℕ) :
    {i | p (digit x i)}.Finite ∧
    ((10:ℕ).digits x).countP p = {i | p (digit x i)}.ncard := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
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

def S (K : ℕ) (X : ℝ) :=
  ((Icc 1 ⌊X⌋₊).filter fun n => oddCount (2^n) ≤ K).card

theorem odd_eq (x : ℕ) : oddCount x = (oddPositions x).ncard := by
  simpa only [decide_eq_true_eq,oddPositions,oddCount] using
    (count_positions (fun d => decide (Odd d)) (by decide) x).2

def mask (s x : ℕ) := (range s).filter fun i => Odd (digit x (i+1))

theorem carry_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ c : ℤ,
    ((fiber s c).card : ℝ) ≤ C * 2.500001^s := by
  obtain ⟨C,hC,h⟩ := largest_uniform (by norm_num : (5:ℝ)/2 < 2.500001)
  refine ⟨C,hC,fun s c => ?_⟩
  rw [← Int.cast_natCast,← f_eq_card,← Dim.five_F]
  exact (Dim.five.F_le _ _).trans (h s)

theorem low_digit (x s i : ℕ) (hi : i < s) : digit (x % 10^s) i = digit x i := by
  have hd : 10^i * 10 ∣ (10:ℕ)^s := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hi
  rw [digit,digit,← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self]

theorem mask_double (s x : ℕ) : (mask s (2*x) : Set ℕ) = largePositions (x % 10^s) := by
  ext i
  simp only [mem_coe,mask,mem_filter,mem_range,Nat.odd_iff,carry,
    largePositions,Set.mem_ofPred_eq]
  rcases lt_or_ge i s with hi|hi
  · rw [low_digit _ _ _ hi]
    have h : digit x i < 10 := Nat.mod_lt _ (by decide)
    omega
  · rw [high_zero (Nat.mod_lt _ (by positivity)) hi]
    omega

/-- Lemma 2.1, including a multiplier and arbitrary leading zeros. -/
theorem parity_pattern {s n : ℕ} (hn : 1 ≤ n) (m : ℕ) {T : Finset ℕ}
    (hT : T ⊆ range s) :
    mask s (m*2^n) = T ↔
      m*2^(n-1) % 10^s ∈ (words s).image (fun x => x + shift T) := by
  have he : m*2^n = 2*(m*2^(n-1)) := by
    rw [← mul_assoc, mul_comm 2 m, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  rw [he, ← Finset.coe_inj, mask_double, ← exact_pattern hT,pattern,mem_filter,
    mem_range,and_iff_right (Nat.mod_lt _ (by positivity))]

theorem mask_card (s x : ℕ) : (mask s x).card ≤ oddCount x := by
  have hf : (oddPositions x).Finite := by
    simpa only [decide_eq_true_eq,oddPositions] using
      (count_positions (fun d => decide (Odd d)) (by decide) x).1
  rw [odd_eq,← Set.ncard_coe_finset,← Set.ncard_image_of_injective _ Nat.succ_injective]
  apply Set.ncard_le_ncard _ hf
  rintro _ ⟨i,hi,rfl⟩
  exact (mem_filter.mp (show i ∈ mask s x from hi)).2

def hits (s : ℕ) (X : ℝ) (a m : ℕ) (b : ℤ) (T : Finset ℕ) :=
  (Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
    1 ≤ b + (a:ℤ)*j ∧ mask s (m*2^(b+(a:ℤ)*j).toNat) = T

theorem mask_union (K s : ℕ) (X B : ℝ) (hB : 0 ≤ B)
    (h : ∀ T ⊆ range s, ((hits s X 1 1 0 T).card : ℝ) ≤ B) :
    (S K X : ℝ) ≤ ((s:ℝ)+1)^K * B := by
  let A := (Icc 1 ⌊X⌋₊).filter fun n => oddCount (2^n) ≤ K
  have hsub : A ⊆ (families s K).biUnion (hits s X 1 1 0) := by
    intro n hn
    obtain ⟨hn',hk⟩ := mem_filter.mp hn
    refine mem_biUnion.mpr ⟨mask s (2^n),mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),(mask_card _ _).trans hk⟩,
      mem_filter.mpr ⟨hn',?_⟩⟩
    have := (mem_Icc.mp hn').1
    simp [this]
  calc
    (S K X : ℝ) ≤ ∑ T ∈ families s K, ((hits s X 1 1 0 T).card : ℝ) := by
      change (A.card : ℝ) ≤ _
      exact_mod_cast ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _T ∈ families s K, B := sum_le_sum fun T hT =>
      h _ (mem_powerset.mp (mem_filter.mp hT).1)
    _ = ((families s K).card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast family_bound s K) hB

end
end CountingV3
