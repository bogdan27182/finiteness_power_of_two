import EvenPowerDigits.Shifts

/-! Digit words as integers and the map from a complete period of powers. -/

namespace EvenPowerDigits

open Finset

def words (j : ℕ) :=
  (range (10^j)).filter fun w => ∀ i ∈ range j, digit w i < 5

def fiber (j : ℕ) (u : ℤ) := (words j).filter (fun w : ℕ => (2:ℤ)^j ∣ (w:ℤ) - u)

theorem mem_words_succ (j w : ℕ) :
    w ∈ words (j+1) ↔ w % 10 < 5 ∧ w / 10 ∈ words j := by
  have hd (i : ℕ) : digit w (i+1) = digit (w/10) i := by
    unfold digit
    rw [pow_succ', Nat.div_div_eq_div_mul]
  simp only [words, mem_filter, mem_range, Nat.div_lt_iff_lt_mul (by decide : 0 < 10),
    pow_succ]
  constructor
  · rintro ⟨hl, hw⟩
    refine ⟨by simpa [digit] using hw 0 (Nat.succ_pos j), hl, fun i hi => ?_⟩
    rw [← hd]
    exact hw _ (Nat.succ_lt_succ hi)
  · rintro ⟨ha, hl, hw⟩
    refine ⟨hl, fun i hi => ?_⟩
    cases i with
    | zero => simpa [digit] using ha
    | succ i => rw [hd]; exact hw _ (Nat.lt_of_succ_lt_succ hi)

/-- The recursive sum visits each integer word exactly once, including zero. -/
theorem wordSum_eq (j : ℕ) (g : ℤ → ℤ) :
    wordSum j g = ∑ w ∈ words j, g w := by
  induction j generalizing g with
  | zero => simp [wordSum, words]
  | succ j ih =>
    simp only [wordSum, ih]
    rw [← Finset.sum_product']
    refine sum_bij (fun p _ => 10 * p.2 + p.1.val) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_words_succ, Nat.mul_add_div (by decide : 0 < 10)]
      obtain ⟨_,hx⟩ := mem_product.mp hp
      have ha := p.1.isLt
      rw [Nat.div_eq_of_lt (by omega : p.1.val < 10), add_zero]
      exact ⟨by omega, hx⟩
    · intro p hp q hq he
      have hp' := p.1.isLt
      have hq' := q.1.isLt
      exact Prod.ext (Fin.ext (by omega)) (by omega)
    · intro w hw
      obtain ⟨ha,hx⟩ := (mem_words_succ _ _).mp hw
      exact ⟨(⟨w%10, ha⟩, w/10), mem_product.mpr ⟨mem_univ _, hx⟩, Nat.div_add_mod _ _⟩
    · intro p hp
      simp

theorem f_eq_card (j : ℕ) (u : ℤ) : f j u = (fiber j u).card := by
  unfold f fiber
  rw [wordSum_eq]
  simp [hit, sum_boole]

theorem digit_congr {x y : ℤ} {i j : ℕ} (hi : i < j) (h : x ≡ y [ZMOD 10^j]) :
    x / 10^i % 10 = y / 10^i % 10 := by
  have hd : (10:ℤ)^i * 10 ∣ 10^j := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (h.of_dvd hd)
  rw [show y = x + 10^i * (10*k) by rw [← mul_assoc, ← hk]; ring,
    Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]

def ending (j : ℕ) (x : ℤ) : ℕ := (x % 10^j).toNat

theorem ending_cast (j : ℕ) (x : ℤ) :
    (ending j x : ℤ) = x % 10^j := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem ending_congr (j : ℕ) (x : ℤ) :
    (ending j x : ℤ) ≡ x [ZMOD 10^j] := by
  unfold Int.ModEq
  rw [ending_cast, Int.emod_emod]

theorem ending_mem_words {j : ℕ} {x : ℤ} (h : passes (range j) x) :
    ending j x ∈ words j := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_, (passes_nat _ _).mp ?_⟩
  · have hl := Int.emod_lt_of_pos x (by positivity : 0 < (10:ℤ)^j)
    rw [← ending_cast] at hl
    exact_mod_cast hl
  · intro i hi
    rw [digit_congr (mem_range.mp hi) (ending_congr j x)]
    exact h i hi

/-- A fixed shift translates the residue class modulo 2^J. In a single
period, two different exponents cannot contribute the same word. -/
theorem tested_le_fiber (l : ℕ) (τ : ℤ) :
    (tested l (range (l+1)) τ).card ≤ (fiber (l+1) (-τ)).card := by
  classical
  have hlen : l+1 ≤ 5^l := Nat.lt_pow_self (by decide)
  apply card_le_card_of_injOn (fun m => ending (l+1) ((2:ℤ)^m - τ))
  · intro m hm
    obtain ⟨hw,hp⟩ := mem_filter.mp hm
    have hm' := hlen.trans (mem_Ico.mp hw).1
    refine mem_filter.mpr ⟨ending_mem_words hp, Int.modEq_iff_dvd.mp ?_⟩
    have h2 : (2:ℤ)^m ≡ 0 [ZMOD 2^(l+1)] :=
      Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hm')
    have hτ := (ending_congr (l+1) ((2:ℤ)^m - τ)).of_dvd
      (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 10) (l+1))
    simpa using ((hτ.trans (h2.sub_right τ)).symm)
  · intro a ha b hb he
    obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp (mem_filter.mp ha).1
    obtain ⟨hb₀,hb₁⟩ := mem_Ico.mp (mem_filter.mp hb).1
    have h10 : (2:ℤ)^a - τ ≡ (2:ℤ)^b - τ [ZMOD 10^(l+1)] := by
      change ending (l+1) ((2:ℤ)^a - τ) = ending (l+1) ((2:ℤ)^b - τ) at he
      exact (ending_congr _ _).symm.trans (he ▸ ending_congr _ _)
    have h10' : 2^a ≡ 2^b [MOD 10^(l+1)] := by
      apply Int.natCast_modEq_iff.mp
      simpa using h10.add_right τ
    have hper := (endings l a b (hlen.trans ha₀) (hlen.trans hb₀)).mp h10'
    rw [pow_succ] at ha₁ hb₁
    have hr : a - 5^l ≡ b - 5^l [MOD 4*5^l] := by
      apply Nat.ModEq.add_left_cancel' (5^l)
      rwa [Nat.add_sub_of_le ha₀, Nat.add_sub_of_le hb₀]
    have := hr.eq_of_lt_of_lt (by omega) (by omega)
    omega

end EvenPowerDigits
