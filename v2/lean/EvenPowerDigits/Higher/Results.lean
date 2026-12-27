import EvenPowerDigits.Higher.Expansion

/-! The moment formula, uniformly in the class, shift and positions.
The dyadic version allows real X and both endpoints are exact. -/

namespace EvenPowerDigits.Higher

open Finset
open scoped Classical

variable {s w a b r h : ℕ} {C : ℝ} {E : Finset ℕ}

theorem moment_error (hw : 1 ≤ w) (hC : 0 < C) (h : Cancellation w E s C)
    (hE : E.Nonempty) (ha : 2*s+(w+2)/3 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*s+w)
    (hr : r ≤ 4) :
    |moment a b r E - d r (b-a+1)| ≤ C * errorRate w := by
  let k := b-a+1
  have he := errorRate_pos hw
  have ht (p : Pair r k) :
      ‖(∑ m ∈ E, phaseAt b (F p) m) - if Same p then (E.card:ℂ) else 0‖ ≤
        C * errorRate w * E.card := by
    by_cases hh : Same p
    · simp [hh,F_zero hh,phaseAt]
      positivity
    obtain ⟨i,U,hf,hU⟩ := valuation hr hh
    have hi : i.val < b-a+1 := i.isLt
    have hu := h i.val (b-2*s) U (by omega) (by omega) (by omega) hU
    rw [Nat.add_sub_of_le (by omega : 2*s ≤ b)] at hu
    rwa [if_neg hh,sub_zero,hf]
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by unfold k; omega)
  have hc : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
  rw [deviation (h := k) rfl r E hE,abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)^(2*r)*E.card),
    div_le_iff₀ (by positivity),← Real.norm_eq_abs,← Complex.norm_real,raw_deviation hab rfl r E]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => ht p)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,pairs_card,Nat.cast_pow]
  unfold k
  ring

def Formula (w s : ℕ) (E : Finset ℕ) (C : ℝ) :=
  ∀ a b r : ℕ, 2*s+(w+2)/3 ≤ a → a ≤ b → b ≤ 2*s+w → 1 ≤ r → r ≤ 4 →
    |moment a b r E - d r (b-a+1)| ≤ C * errorRate w

/-- Corollary 4.5 in the period window and on [X,2X). -/
theorem higher_moments_of (hbound : QuadraticAt 1.001 gain) :
    ∃ C : ℝ, 0 < C ∧ ∀ s w : ℕ, 1 ≤ w → w ≤ s → ∀ τ : ℤ, ∀ c : ℕ,
      ((suffixClass s w τ c).Nonempty → Formula w s (suffixClass s w τ c) C) ∧
      (∀ X : ℝ, 1 ≤ X → s+w = ⌊Real.logb 5 X⌋₊ → (dyadicClass X s w τ c).Nonempty →
        Formula w s (dyadicClass X s w τ c) C) := by
  obtain ⟨C,hC,h⟩ := segment_cancellation_of hbound
  refine ⟨C,hC,fun s w hw hws τ c => ⟨?_,?_⟩⟩
  · intro hn a b r ha hab hb _ hr
    obtain ⟨m,hm,_,_,_,he⟩ := suffix_segment hw hws hn
    rw [he] at hn ⊢
    exact moment_error hw hC (h hw hws hm le_rfl (by omega) hn) hn ha hab hb hr
  intro X hx hj hn a b r ha hab hb _ hr
  obtain ⟨m,T,hm,hl,hu,he⟩ := dyadic_segment hx hw hws hj hn
  rw [he] at hn ⊢
  exact moment_error hw hC (h hw hws hm hl hu hn) hn ha hab hb hr

theorem higher_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ s w : ℕ, 1 ≤ w → w ≤ s → ∀ τ : ℤ, ∀ c : ℕ,
      ((suffixClass s w τ c).Nonempty → Formula w s (suffixClass s w τ c) C) ∧
      (∀ X : ℝ, 1 ≤ X → s+w = ⌊Real.logb 5 X⌋₊ → (dyadicClass X s w τ c).Nonempty →
        Formula w s (dyadicClass X s w τ c) C) :=
  higher_moments_of sharp_quadratic

end EvenPowerDigits.Higher
