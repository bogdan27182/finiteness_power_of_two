module

public import EvenPowerDigits.Dimension.Decimal
public import EvenPowerDigits.Residues
public import EvenPowerDigits.Search.Bounded

@[expose] public section


namespace EvenPowerDigits.Statements

noncomputable section

open Finset
open scoped Pointwise Classical

/-- The bijection used before the proof of Corollary 5.2. No carry is
produced when the prescribed positions of a word in D are raised by 5. -/
theorem digit_add_five {x i : ℕ} (h : digit x i < 5) (k : ℕ) :
    digit (x + 5*10^i) k = if k = i then digit x i + 5 else digit x k := by
  have he : digit (x+5*10^i) i = digit x i + 5 := by
    unfold digit at *
    rw [Nat.add_mul_div_right _ _ (by positivity)]
    omega
  by_cases hk : k = i
  · rw [if_pos hk,hk,he]
  have hh := digit_sub_five (x := x+5*10^i) (i := i) (by omega) k
  rw [Nat.add_sub_cancel,if_neg hk] at hh
  rw [if_neg hk,hh]

theorem digit_add_shift {x : ℕ} (hx : admissible x) (T : Finset ℕ) (k : ℕ) :
    digit (x+shift T) k = if k ∈ T then digit x k + 5 else digit x k := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp [shift]
  | @insert i T hi ih =>
    have hh : digit (x+shift T) i < 5 := by rw [ih,if_neg hi]; exact hx _
    rw [show shift (insert i T) = shift T + 5*10^i by rw [shift,shift,sum_insert hi,add_comm],
      ← add_assoc,digit_add_five hh,ih,ih]
    by_cases h : k = i <;> simp [h,hi]

theorem no_high {x j : ℕ} (h : ∀ i ≥ j, digit x i = 0) : x < 10^j := by
  by_contra! hle
  have hp := Nat.le_log_of_pow_le (by decide : 1 < 10) hle
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  rw [pow_succ] at ht
  have hk := h _ hp
  have hz : 0 < x := lt_of_lt_of_le (by positivity) hle
  have hu := Nat.div_pos (Nat.pow_log_le_self 10 hz.ne') (by positivity)
  rw [mul_comm] at ht
  have hl := (Nat.div_lt_iff_lt_mul (by positivity)).mpr ht
  unfold digit at hk
  rw [Nat.mod_eq_of_lt hl] at hk
  omega

variable {x j : ℕ} {u : ℤ} {T : Finset ℕ}

theorem high_zero (hx : x < 10^j) {i : ℕ} (hi : j ≤ i) : digit x i = 0 := by
  rw [digit,Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) hi))]

theorem words_iff : x ∈ words j ↔ x < 10^j ∧ admissible x := by
  rw [words,mem_filter,mem_range]
  refine and_congr_right (fun hx => ⟨?_,fun h i _ => h i⟩)
  intro h i
  rcases lt_or_ge i j with hi|hi
  · exact h i (mem_range.mpr hi)
  rw [high_zero hx hi]
  decide

def pattern (j : ℕ) (T : Finset ℕ) :=
  (range (10^j)).filter fun x => largePositions x = (T : Set ℕ)

theorem restore (hT : T ⊆ range j) (hx : x ∈ words j) :
    x + shift T ∈ pattern j T := by
  obtain ⟨hl,ha⟩ := words_iff.mp hx
  refine mem_filter.mpr ⟨mem_range.mpr (no_high ?_),?_⟩
  · intro i hi
    have hh : i ∉ T := fun h => hi.not_gt (mem_range.mp (hT h))
    rw [digit_add_shift ha,if_neg hh,high_zero hl hi]
  ext i
  simp only [largePositions,Set.mem_ofPred,mem_coe,digit_add_shift ha]
  have := ha i
  split <;> simp_all

theorem remove (hx : x ∈ pattern j T) :
    shift T ≤ x ∧ x - shift T ∈ words j := by
  obtain ⟨hl,he⟩ := mem_filter.mp hx
  have hh (i : ℕ) : 5 ≤ digit x i ↔ i ∈ T := by
    change i ∈ largePositions x ↔ _
    rw [he,mem_coe]
  obtain ⟨hle,hd⟩ := digit_sub_shift (fun i hi => (hh i).mpr hi)
  refine ⟨hle,words_iff.mpr ⟨(Nat.sub_le _ _).trans_lt (mem_range.mp hl),fun i => ?_⟩⟩
  have hi := hh i
  have hu : digit x i < 10 := Nat.mod_lt _ (by decide)
  rw [hd]
  split
  · omega
  next hn => exact lt_of_not_ge (mt hi.mp hn)

theorem exact_pattern (hT : T ⊆ range j) :
    pattern j T = (words j).image (fun x => x+shift T) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hle,hh⟩ := remove hw
    exact mem_image.mpr ⟨_,hh,Nat.sub_add_cancel hle⟩
  intro hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact restore hT hx

theorem pattern_size (hT : T ⊆ range j) :
    (pattern j T).card = 5^j := by
  rw [exact_pattern hT,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),words_card]

theorem exact_residue (hT : T ⊆ range j) (u : ℤ) :
    ((pattern j T).filter fun w : ℕ => (w:ℤ) ≡ u [ZMOD 2^j]) =
      (fiber j (u-shift T)).image (fun x => x+shift T) := by
  ext w
  rw [mem_filter,exact_pattern hT]
  constructor
  · rintro ⟨hw,hc⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    rw [sub_sub_eq_add_sub,← Nat.cast_add]
    exact hc.symm.dvd
  intro hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  rw [sub_sub_eq_add_sub,← Nat.cast_add] at hd
  exact ⟨mem_image.mpr ⟨_,hx,rfl⟩,(Int.modEq_iff_dvd.mpr hd).symm⟩

theorem pattern_bound (hT : T ⊆ range j) (u : ℤ) :
    let A := (pattern j T).filter fun w : ℕ => (w:ℤ) ≡ u [ZMOD 2^j]
    (A.card:ℝ) = f j (u-shift T) ∧ (A.card:ℝ) ≤ Dim.five.M j := by
  dsimp only
  rw [exact_residue hT,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
    ← Int.cast_natCast,← f_eq_card,← Dim.five_F]
  exact ⟨rfl,Dim.five.F_le _ _⟩

def families (j K : ℕ) :=
  (range j).powerset.filter (fun T => T.card ≤ K)

theorem family_bound (j K : ℕ) : (families j K).card ≤ (j+1)^K := by
  refine (card_le_card (t := masks (range j) K) ?_).trans (by simpa using card_masks (range j) K)
  intro T hT
  exact mem_masks (mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2

def indices (x : ℕ) := (finite_largePositions x).toFinset

theorem indices_eq (x : ℕ) : (indices x : Set ℕ) = largePositions x := by simp [indices]

theorem indices_card (x : ℕ) : (indices x).card = (largePositions x).ncard := by
  rw [← Set.ncard_coe_finset,indices_eq]

theorem indices_lt (hx : x < 10^j) : indices x ⊆ range j := by
  intro i hi
  have hh : 5 ≤ digit x i := by
    change i ∈ largePositions x
    rw [← indices_eq]
    exact hi
  by_contra hn
  rw [high_zero hx (not_lt.mp (mt mem_range.mpr hn))] at hh
  omega

theorem family_exact (j K : ℕ) (u : ℤ) :
    ((exceptional j u K).card : ℝ) = ∑ T ∈ families j K, (f j (u-shift T):ℝ) := by
  have hf : Set.MapsTo indices (exceptional j u K : Set ℕ) (families j K : Set (Finset ℕ)) := by
    intro w hw
    obtain ⟨hl,_,hk⟩ := mem_filter.mp (show w ∈ exceptional j u K from hw)
    exact mem_filter.mpr ⟨mem_powerset.mpr (indices_lt (mem_range.mp hl)),
      (indices_card w).le.trans hk⟩
  rw [card_eq_sum_card_fiberwise hf,Nat.cast_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨ht,hk⟩ := mem_filter.mp hT
  have he : ((exceptional j u K).filter fun w => indices w = T) =
      ((pattern j T).filter fun w : ℕ => (w:ℤ) ≡ u [ZMOD 2^j]) := by
    ext x
    rw [exceptional,pattern,mem_filter,mem_filter,mem_filter,mem_filter,← indices_eq,
      Finset.coe_inj,← Int.modEq_iff_dvd,Set.ncard_coe_finset]
    constructor
    · exact fun ⟨⟨hl,hd,_⟩,hi⟩ => ⟨⟨hl,hi⟩,hd.symm⟩
    rintro ⟨⟨hl,rfl⟩,hd⟩
    exact ⟨⟨hl,hd.symm,hk⟩,rfl⟩
  rw [he]
  exact (pattern_bound (mem_powerset.mp ht) u).1

theorem family_upper (j K : ℕ) (u : ℤ) :
    ((exceptional j u K).card : ℝ) ≤ ((j:ℝ)+1)^K * Dim.five.M j := by
  rw [family_exact]
  refine (sum_le_sum (g := fun _ => Dim.five.M j) (fun T _ => ?_)).trans ?_
  · rw [← Dim.five_F]
    exact Dim.five.F_le _ _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast family_bound j K)
    (zero_le_one.trans (Dim.five.M_one j))

end
end EvenPowerDigits.Statements
