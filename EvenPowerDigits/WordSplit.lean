module

public import EvenPowerDigits.Characters

@[expose] public section


/-! Splitting a word into its r lowest digits and its M highest digits.
The conditional residue for the second word is needed at every split. -/

namespace EvenPowerDigits

open Finset

theorem mem_words_split (r M X : ℕ) :
    X ∈ words (r+M) ↔ X%10^r ∈ words r ∧ X/10^r ∈ words M := by
  have he := passes_split_aux r M X
  simp only [mem_range] at he
  simp only [words, mem_filter, mem_range, Nat.mod_lt _ (by positivity : 0 < 10^r),
    true_and, Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^r), pow_add, he]
  rw [mul_comm (10^M)]
  tauto
where
  passes_split_aux (r M X : ℕ) :
      (∀ i ∈ range (r+M), digit X i < 5) ↔
      (∀ i ∈ range r, digit (X%10^r) i < 5) ∧ (∀ i ∈ range M, digit (X/10^r) i < 5) := by
    have low (i : ℕ) (hi : i < r) : digit (X%10^r) i = digit X i := by
      unfold digit
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self X, ← pow_succ,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi)]
    have high (i : ℕ) : digit (X/10^r) i = digit X (r+i) := by
      unfold digit
      rw [Nat.div_div_eq_div_mul, pow_add]
    constructor
    · intro h
      constructor <;> intro i hi
      · rw [low i (mem_range.mp hi)]
        exact h _ (mem_range.mpr (by have := mem_range.mp hi; omega))
      · rw [high]
        exact h _ (mem_range.mpr (by have := mem_range.mp hi; omega))
    · rintro ⟨hl,hh⟩ i hi
      by_cases h : i < r
      · rw [← low i h]; exact hl i (mem_range.mpr h)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [← high]
      exact hh _ (mem_range.mpr (by have := mem_range.mp hi; omega))

theorem words_split (r M : ℕ) (g : ℕ → ℂ) :
    ∑ X ∈ words (r+M), g X = ∑ x ∈ words r, ∑ z ∈ words M, g (x + 10^r*z) := by
  rw [← sum_product']
  symm
  have he (x z : ℕ) (hx : x ∈ words r) :
      (x+10^r*z)/10^r = z ∧ (x+10^r*z)%10^r = x :=
    (Nat.div_mod_unique (by positivity)).mpr ⟨rfl,mem_range.mp (mem_filter.mp hx).1⟩
  refine sum_bij' (fun p _ => p.1 + 10^r*p.2) (fun X _ => (X%10^r,X/10^r))
    ?_ ?_ ?_ (fun X _ => Nat.mod_add_div X _) (fun _ _ => rfl)
  · rintro ⟨x,z⟩ hp
    obtain ⟨hx,hz⟩ := mem_product.mp hp
    rw [mem_words_split]
    exact ⟨(he x z hx).2.symm ▸ hx, (he x z hx).1.symm ▸ hz⟩
  · intro X hX
    exact mem_product.mpr ((mem_words_split _ _ _).mp hX)
  · rintro ⟨x,z⟩ hp
    have h := he x z (mem_product.mp hp).1
    exact Prod.ext h.2 h.1

theorem coarse_iff {r : ℕ} {x z : ℕ} {V : ℤ} :
    (2:ℤ)^r ∣ ((x+10^r*z:ℕ):ℤ)-V ↔ (2:ℤ)^r ∣ (x:ℤ)-V := by
  push_cast
  rw [add_sub_right_comm]
  exact dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 10) _) _)

theorem upper_residue (r M : ℕ) (V : ℤ) :
    ∃ U : ℕ → ℤ, ∀ x z : ℕ,
    (2:ℤ)^(r+M) ∣ ((x+10^r*z:ℕ):ℤ)-V ↔
    (2:ℤ)^r ∣ (x:ℤ)-V ∧ (2:ℤ)^M ∣ (z:ℤ)-U x := by
  have hc : IsCoprime ((2:ℤ)^M) (5^r) :=
    ((show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow_left).pow_right
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨fun x => -b * (((x:ℤ)-V) / 2^r),fun x z => ?_⟩
  by_cases hx : (2:ℤ)^r ∣ (x:ℤ)-V
  · rw [and_iff_right hx]
    obtain ⟨k,hk⟩ := hx
    push_cast
    rw [add_sub_right_comm, hk, Int.mul_ediv_cancel_left _ (by positivity),
      show (10:ℤ) = 2*5 by decide, mul_pow, pow_add, mul_assoc ((2:ℤ)^r),
      ← mul_add, mul_dvd_mul_iff_left (by positivity)]
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨b*u + a*z,?_⟩
      linear_combination b*hu - (z:ℤ)*hab
    · rintro ⟨u,hu⟩
      refine ⟨5^r*u + a*k,?_⟩
      linear_combination (5:ℤ)^r*hu - k*hab
  · simp only [hx,false_and,iff_false]
    exact fun h => hx (coarse_iff.mp ((pow_dvd_pow _ (Nat.le_add_right r M)).trans h))

theorem fiber_split (r M : ℕ) (V : ℤ) :
    ∃ U : ℕ → ℤ, ∀ g : ℕ → ℂ, ∑ X ∈ fiber (r+M) V, g X =
      ∑ x ∈ fiber r V, ∑ z ∈ fiber M (U x), g (x+10^r*z) := by
  obtain ⟨U,hU⟩ := upper_residue r M V
  refine ⟨U,fun g => ?_⟩
  rw [fiber, sum_filter, words_split, fiber, sum_filter]
  apply sum_congr rfl
  intro x _
  simp_rw [hU]
  by_cases hx : (2:ℤ)^r ∣ (x:ℤ)-V <;> simp [hx,fiber,sum_filter]

end EvenPowerDigits
