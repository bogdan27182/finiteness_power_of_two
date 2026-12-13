import EvenPowerDigits.Questions.Criterion

/-! Averaging the class-by-class formula of Corollary 4.5 on a complete
period. In particular the fourth moment has order h^(-2) throughout
the available interval when w is large. -/

namespace EvenPowerDigits.Questions

open Finset Filter Higher Lift
open scoped Topology Classical

variable {E : Finset ℕ} {l s w a b r : ℕ} {C : ℝ} {τ : ℤ}

private theorem centered (a b r : ℕ) {D B : ℝ}
    (h : E.Nonempty → |moment a b r E - D| ≤ B) :
    |(∑ m ∈ E, ‖Z a b m‖^(2*r)) - D*E.card| ≤ B*E.card := by
  by_cases hn : E.Nonempty
  · have hc : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hn
    have he := h hn
    rw [moment,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm (E.card:ℝ)] at he
    exact he
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem average (hE : E.Nonempty) (M : ℕ) (hM : 0 < M)
    (h : ∀ c < M, (E.filter fun m => m%M = c).Nonempty →
      Formula w s (E.filter fun m => m%M = c) C) : Formula w s E C := by
  intro a b r ha hab hb hr hr'
  have hc : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
  have hm : ∀ m ∈ E, m%M ∈ range M := fun m _ => mem_range.mpr (Nat.mod_lt m hM)
  have he : (E.card:ℝ) = ∑ c ∈ range M, ((E.filter fun m => m%M = c).card:ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun m => m%M) hm,Nat.cast_sum]
  rw [moment,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc,
    mul_comm (E.card:ℝ),← sum_fiberwise_of_maps_to hm,he,mul_sum,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc =>
    centered a b r (fun hn => h c (mem_range.mp hc) hn a b r ha hab hb hr hr'))

theorem suffix_nonempty (l : ℕ) (τ : ℤ) : (tested l (suffix l) τ).Nonempty := by
  have hs : (0:ℝ) < (tested l (suffix l) τ).card :=
    lt_of_lt_of_le (by positivity) (period_bounds l τ).1
  exact card_pos.mp (by exact_mod_cast hs)

theorem averaged_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ l s w : ℕ, 1 ≤ w → w ≤ s → s+w = l+1 →
    ∀ τ : ℤ, Formula w s (tested l (suffix l) τ) C := by
  obtain ⟨C,hC,h⟩ := higher_moments
  refine ⟨C,hC,fun l s w hw hws hj τ =>
    average (suffix_nonempty l τ) (period s) (period_pos _) ?_⟩
  intro c _
  have he : (tested l (suffix l) τ).filter (fun m => m%period s = c) = suffixClass s w τ c := by
    ext m
    simp only [suffixClass,classOn,hj,Nat.add_sub_cancel,mem_filter,tested,window,Low]
    unfold suffix
    tauto
  rw [he]
  exact (h s w hw hws τ c).1

theorem error_small (C : ℝ) :
    ∀ᶠ w : ℕ in atTop, C * errorRate w * (w:ℝ)^2 < 1/2 := by
  have hr : (5:ℝ)^(-(0.01440:ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity) hr).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with w hw
  rw [errorRate,Real.rpow_mul_natCast (by norm_num)]
  linarith only [hw]

theorem fourth_between (hw : 1 ≤ w) (hC : 0 < C)
    (he : C * errorRate w * (w:ℝ)^2 < 1/2)
    (hf : Formula w s E C) (ha : 2*s+(w+2)/3 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*s+w) :
    let h := ((b-a+1:ℕ):ℝ)
    1/(2*h^2) ≤ moment a b 2 E ∧ moment a b 2 E ≤ 3/h^2 := by
  let h := ((b-a+1:ℕ):ℝ)
  have h₁ : 1 ≤ h := by unfold h; exact_mod_cast (show 1 ≤ b-a+1 by omega)
  have h₂ : h ≤ w := by unfold h; exact_mod_cast (show b-a+1 ≤ w by omega)
  have hp : 0 < h := by linarith
  have hc := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ 2)
    (mul_nonneg hC.le (errorRate_pos hw).le)).trans he.le
  have hh : C * errorRate w ≤ 1/(2*h^2) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hd : 1/h^2 ≤ d 2 (b-a+1) ∧ d 2 (b-a+1) ≤ 2/h^2 := by
    rw [d_two]
    change 1/h^2 ≤ (2*h^2-h)/h^4 ∧ (2*h^2-h)/h^4 ≤ 2/h^2
    constructor <;> field_simp <;> nlinarith
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hf a b 2 ha hab hb (by decide) (by decide))
  change 1/(2*h^2) ≤ moment a b 2 E ∧ moment a b 2 E ≤ 3/h^2
  rw [show 1/(2*h^2) = 1/h^2/2 by ring] at hh ⊢
  rw [show 2/h^2 = 2*(1/h^2) by ring] at hd
  rw [show 3/h^2 = 3*(1/h^2) by ring]
  constructor <;> linarith only [hd.1,hd.2,hlo,hhi,hh,show 0 ≤ 1/h^2 by positivity]

theorem fourth_order :
    ∀ᶠ w : ℕ in atTop, ∀ l s : ℕ, w ≤ s → s+w = l+1 → ∀ τ : ℤ,
    ∀ a b : ℕ, 2*s+(w+2)/3 ≤ a → a ≤ b → b ≤ 2*s+w →
      let h := ((b-a+1:ℕ):ℝ)
      1/(2*h^2) ≤ moment a b 2 (tested l (suffix l) τ) ∧
        moment a b 2 (tested l (suffix l) τ) ≤ 3/h^2 := by
  obtain ⟨C,hC,h⟩ := averaged_moments
  filter_upwards [error_small C,eventually_ge_atTop 1] with w hw hw'
  exact fun l s hws hj τ _ _ ha hab hb =>
    fourth_between hw' hC hw (h l s w hw' hws hj τ) ha hab hb

end EvenPowerDigits.Questions
