import EvenPowerDigits.Spectrum.PairError
import EvenPowerDigits.Higher.Intervals

namespace EvenPowerDigits.Spectrum

noncomputable section

open Finset Filter Higher Lift
open scoped Pointwise Classical

theorem lower_eq {w s l : ℕ} (hj : s+w = l+1) (hw : w = (l+1)/2) (τ : ℤ) (a : ℕ) :
    lowerClass l τ a = suffixClass s w τ a := by
  ext n
  have he : classModulus l = period s := by
    rw [classModulus,period,show l+1-(l+1)/2 = s by omega]
  simp only [lowerClass,inClass,tested,window,suffixClass,classOn,mem_filter,hj,he,
    Nat.add_sub_cancel,Low]
  tauto

/-- Apply Lemmas 4.1 and 4.2 with the same affine parameters on the whole
class. The sum is bounded for every frequency with the specified valuation. -/
theorem cancellation {ρ : ℝ} (hρ : 0 < ρ) (hq : QuadraticBound (gain ρ)) :
    ClassCancellation (gain ρ) := by
  obtain ⟨C,hC,h⟩ := Wsum_bound_at hq
  have hg : 0 < gain ρ := by unfold gain; positivity
  refine ⟨81*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with l hl
  intro τ a _ w v hv U hU u
  let s := l+1-w
  have hw : w = (l+1)/2 := rfl
  have hj : s+w = l+1 := by unfold s; omega
  have h₀ : 1 ≤ w := by omega
  have hws : w ≤ s := by unfold s; omega
  have hb : topIndex (l+1) = 2*s+w := rfl
  rw [lower_eq hj hw τ a,hb]
  by_cases hn : (suffixClass s w τ a).Nonempty
  · obtain ⟨m,hm,_,_,_,he⟩ := suffix_segment h₀ hws hn
    rw [he] at hn ⊢
    obtain ⟨A⟩ := affine_exists h₀ hws (by omega : s+w ≤ m)
      (low_of_nonempty h₀ hws (by omega) hn)
    obtain ⟨A',B,ha,_,hc⟩ := A.complete h₀ hws hm le_rfl le_rfl hv hU
    let x := fun n : ℕ => (((5^v * U : ℤ) : ℝ) * ((2:ℝ)^n / 10^(2*s+w)))
    refine le_trans (b := ‖∑ n ∈ segment s w m (5^w) τ, e (x n)‖) ?_ ?_
    · simpa only [x,mul_assoc] using cos_sum_le (segment s w m (5^w) τ) x u
    have hu := h w _ A.hv _ B ha (w-v) (by omega) (by omega)
    rw [show w-(w-v) = v by omega] at hu
    exact hc.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,abs_zero]
  positivity

theorem saving {ρ η : ℝ} {height : ℕ → ℕ} (hρ : 0 < ρ) (hr : ρ ≤ 2.500012)
    (hg : ratio ρ < 1) (hd : decay ρ η < 1)
    (hlen : ∀ J i, i < height J → 2*i+1 < J/2) (hm : ∀ J, (height J:ℝ) ≤ η*(J/2:ℕ))
    (ht : ∀ l, 2*height (l+1)+1 ≤ topIndex (l+1)) (hq : QuadraticBound (gain ρ)) :
    ClassSaving height := by
  have hp (x : ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.0019409060152) (digit_test.2.2.1 x)
  have hu (x : ℝ) (hx : InArcs x) :=
    le_trans (by norm_num : (2.007:ℝ) ≤ 2.0077402934987) (digit_test.2.2.2 x hx)
  refine saving_of_test ht hp hu ⟨2,by norm_num,?_⟩
  filter_upwards [relative_vanishes hρ hr hg hd hlen hm (cancellation hρ hq) 1 zero_lt_one]
    with l hl
  intro τ a ha
  by_cases hn : (lowerClass l τ a).Nonempty
  · have hc : (0:ℝ) < (lowerClass l τ a).card := by exact_mod_cast card_pos.mpr hn
    have hh := (div_lt_iff₀ hc).mp (hl τ a ha hn)
    linarith only [le_abs_self _ |>.trans hh.le]
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem full_saving (hq : QuadraticBound (gain 1.41)) : ClassSaving fullHeight := by
  refine saving (by norm_num) (by norm_num) full_rates.1 full_rates.2 full_decay.length
    ?_ full_length hq
  intro J
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  exact_mod_cast (show fullHeight J * 50 ≤ 3 * (J/2) by unfold fullHeight; omega)

theorem short_saving (hq : QuadraticBound (gain 1.54)) : ClassSaving shortHeight := by
  refine saving (by norm_num) (by norm_num) short_rates.1 short_rates.2 short_decay.length
    ?_ short_length hq
  intro J
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast (show shortHeight J * 20 ≤ J/2 by unfold shortHeight; omega)

end
end EvenPowerDigits.Spectrum
