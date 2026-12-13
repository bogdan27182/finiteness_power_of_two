import EvenPowerDigits.Spectrum.Geometric
import EvenPowerDigits

namespace EvenPowerDigits.Spectrum

open Real Finset Filter
open scoped Classical

variable {ρ η : ℝ} {height : ℕ → ℕ} {l w h : ℕ}

theorem in_group {u : ℤ} {i : Fin h} (hu : u ∈ group i) : InGroup i.val u := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  obtain ⟨z,hz⟩ := first_term (mem_filter.mp hs).2
  have hh := freq_unit _ (mem_filter.mp hs).2.1
  exact ⟨_,by omega,hz⟩

theorem pair_error (hρ : 0 < ρ) (hr : ρ ≤ 2.500012)
    (hlen : ∀ J i, i < height J → 2*i+1 < J/2) (hs : ClassCancellation (gain ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let h := height (l+1)
    let w := (l+1)/2
    let A := lowerClass l τ a
    |(∑ m ∈ A, classTest digitPolynomial height l τ m) - A.card| ≤
      C * w * 2.500012^w * 3.295^h * slope ρ ^ w * ∑ i : Fin h, ratio ρ ^ i.val := by
  obtain ⟨C,hC,hc⟩ := hs
  have hg : 0 < gain ρ := by unfold gain; positivity
  refine ⟨C*((6/5)/gain ρ),by positivity,?_⟩
  filter_upwards [hc] with l hl
  intro τ a ha h w A
  let x := fun m : ℕ => ((2:ℝ)^m-τ)/10^topIndex (l+1)
  let D := C*w*2.500012^w
  have hd : 0 ≤ D := by unfold D; positivity
  let M := fun i : Fin h => D*(((6/5)/gain ρ)*slope ρ^w*((6/5)^2/gain ρ)^i.val)
  have he (i : Fin h) (u : ℤ) (hu : u ∈ group i) : ‖∑ m ∈ A, e ((u:ℝ)*x m)‖ ≤ M i := by
    obtain ⟨v,U,hv,hU,rfl⟩ := (in_group hu).split
    have hv' : v ≤ 2*i.val+1 := by omega
    have hvw := hv'.trans_lt (hlen _ _ i.isLt)
    refine e_sum_le A _ (fun t => ?_)
    let f : ℤ := 5^v*U
    have hh := hl τ a ha v hvw U hU (t-2*π*f*((τ:ℝ)/10^topIndex (l+1)))
    rw [mul_assoc (C*_ * _) _ _] at hh
    refine le_trans (le_of_eq ?_) (hh.trans
      (mul_le_mul_of_nonneg_left (one_term hρ hr i w hv') hd))
    congr 1
    refine sum_congr rfl fun m _ => ?_
    unfold x f
    congr 1
    ring
  refine (error A x M he).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := mul_le_mul_of_nonneg_left (mass_term hρ i w) hd
  unfold M D
  unfold D at hi
  linarith only [hi]

theorem scale_bound (hρ : 0 < ρ) (hh : (h:ℝ) ≤ η*w) :
    2.500012^w * 3.295^h * slope ρ ^ w ≤ decay ρ η ^ w * 2.499988^w := by
  have hs := slope_pos hρ
  have hm : (3.295:ℝ)^h ≤ (3.295^η)^w := by
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hh
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
  change _ ≤ (2.500012/2.499988 * 3.295^η * slope ρ)^w * 2.499988^w
  rw [← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (by congr 1; field_simp)

theorem relative_error (hρ : 0 < ρ) (hr : ρ ≤ 2.500012) (hg : ratio ρ < 1)
    (hlen : ∀ J i, i < height J → 2*i+1 < J/2) (hm : ∀ J, (height J:ℝ) ≤ η*(J/2:ℕ))
    (hs : ClassCancellation (gain ρ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let w := (l+1)/2
    let A := lowerClass l τ a
    A.Nonempty → |(∑ m ∈ A, classTest digitPolynomial height l τ m) - A.card| / A.card ≤
      C * w * decay ρ η ^ w := by
  obtain ⟨C,hC,h⟩ := pair_error hρ hr hlen hs
  have hpos := sub_pos.mpr hg
  have hslope := slope_pos hρ
  have hd : 0 < decay ρ η := by unfold decay; positivity
  refine ⟨C * (1/(1-ratio ρ)) * 4294967296,by positivity,?_⟩
  filter_upwards [h] with l hl
  intro τ a ha w A hn
  have hv : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hn
  have hc : 2.499988^w ≤ 4294967296 * (A.card:ℝ) := class_lower hn
  let k := height (l+1)
  have he := (scale_bound hρ (hm (l+1))).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [div_le_iff₀ hv]
  refine (hl τ a ha).trans ((mul_le_mul_of_nonneg_left (geometric hρ hg k)
    (by positivity)).trans ?_)
  have hp := mul_le_mul_of_nonneg_left he
    (show 0 ≤ C*w*(1/(1-ratio ρ)) by positivity)
  unfold k w at *
  linarith only [hp]

open scoped Topology

theorem relative_vanishes (hρ : 0 < ρ) (hr : ρ ≤ 2.500012) (hg : ratio ρ < 1)
    (hd : decay ρ η < 1)
    (hlen : ∀ J i, i < height J → 2*i+1 < J/2) (hm : ∀ J, (height J:ℝ) ≤ η*(J/2:ℕ))
    (hs : ClassCancellation (gain ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let A := lowerClass l τ a
    A.Nonempty → |(∑ m ∈ A, classTest digitPolynomial height l τ m) - A.card| / A.card < ε := by
  obtain ⟨C,_,h⟩ := relative_error hρ hr hg hlen hm hs
  have hw : Tendsto (fun l : ℕ => (l+1)/2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n)] with l hl
    omega
  have ht := ((vanishing hρ hd).comp hw).const_mul C
  rw [mul_zero] at ht
  filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with l hl he
  intro τ a ha A hn
  refine lt_of_le_of_lt (hl τ a ha hn) ?_
  rw [mul_assoc]
  exact he

theorem full_relative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let A := lowerClass l τ a
    A.Nonempty → |(∑ m ∈ A, classTest digitPolynomial fullHeight l τ m) - A.card| / A.card < ε := by
  apply relative_vanishes (by norm_num) (by norm_num) full_rates.1 full_rates.2
    full_decay.length _ class_cancellation ε hε
  intro J
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  exact_mod_cast (show fullHeight J * 50 ≤ 3 * (J/2) by unfold fullHeight; omega)

theorem short_relative (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let A := lowerClass l τ a
    A.Nonempty → |(∑ m ∈ A, classTest digitPolynomial shortHeight l τ m) - A.card| / A.card < ε := by
  apply relative_vanishes (by norm_num) (by norm_num) short_rates.1 short_rates.2
    short_decay.length _ (class_of_quadratic (by unfold gain; positivity) short_quadratic) ε hε
  intro J
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast (show shortHeight J * 20 ≤ J/2 by unfold shortHeight; omega)

end EvenPowerDigits.Spectrum
