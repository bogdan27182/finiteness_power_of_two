module

public import CountingV3.Projection
public import CountingV3.Fejer
public import CountingV3.Reciprocal

@[expose] public section


/-! Completing the h interval by a positive kernel. Shortening the
kernel by two places allows a direct lower bound without centering.
The quadratic argument is recovered separately for each lower word. -/
namespace CountingV3.Completion
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def width (k : ℕ) := 5^(k-2)
def kernel (l k : ℕ) (h : R5 (l+k)) :=
  ‖peak (l+k) (width k) h.val‖^2 / (width k:ℝ)

theorem kernel_nonneg (l k : ℕ) (h : R5 (l+k)) : 0 ≤ kernel l k h := by
  unfold kernel; positivity

theorem kernel_short {k : ℕ} (hk : k ≤ 2) (l : ℕ) (h : R5 (l+k)) :
    kernel l k h = 1 := by
  simp [kernel,width,Nat.sub_eq_zero_of_le hk,peak,chi]

theorem kernel_interval (l k : ℕ) {h : ℕ} (hh : h ≤ 5^l) :
    (5:ℝ)^k ≤ 100 * kernel l k h := by
  by_cases hk : k ≤ 2
  · rw [kernel_short hk, mul_one]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hk).trans (by norm_num)
  have he : 5^(l+k) = 5^l * (25*width k) := by
    rw [pow_add,width,show 25 = (5:ℕ)^2 by decide,← pow_add 5 2,Nat.add_sub_of_le (by omega)]
  have hw : 0 < width k := by unfold width; positivity
  have h₀ : 6*width k*h ≤ 5^(l+k) := by
    rw [he]
    nlinarith only [Nat.mul_le_mul_left (width k) hh,Nat.zero_le (5^l*width k)]
  have h₁ : ((h:R5 (l+k)).val:ℤ) ≡ h [ZMOD 5^(l+k)] := by
    rw [← int_cast,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  have hp := peak_lower h₀ h₁
  have he' : (5:ℝ)^k = 25*width k := by
    exact_mod_cast (show 5^k = 25*width k by
      rw [width,show 25 = (5:ℕ)^2 by decide,← pow_add,Nat.add_sub_of_le (by omega)])
  rw [kernel,he',← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [sq_le_sq₀ (by positivity) (norm_nonneg _) |>.mpr hp]

def quad {s : ℕ} (C W : ℕ) (θ : R5 s) : R5 s := -θ * W * W * (C:R5 s)⁻¹

def linear {s : ℕ} (x : ℝ) (W : ℕ) (θ : R5 s) :=
  if IsUnit θ then liftAbs s (x + (-θ*W).val) else 0

def base (s J : ℕ) (x : ℝ) (θ : R5 s) := ∑ W ∈ lowerWords s J, linear x W θ
def twist (l k J C : ℕ) (x : ℝ) (θ : R5 (l+k)) :=
  ∑ W ∈ lowerWords (l+k) J, (kernel l k (quad C W θ) - 1) * linear x W θ

theorem linear_nonneg {s : ℕ} (x : ℝ) (W : ℕ) (θ : R5 s) : 0 ≤ linear x W θ := by
  unfold linear
  split
  · exact lift_nonneg ..
  · exact le_rfl

theorem twist_zero (l J C : ℕ) (x : ℝ) (θ : R5 (l+0)) : twist l 0 J C x θ = 0 := by
  simp [twist,kernel_short (by decide : 0 ≤ 2)]

theorem recover {C W : ℕ} (hc : ¬5 ∣ C) (hw : ¬5 ∣ W) (s h : ℕ) :
    -(slope s C h W) * W = (phase s C h W:R5 s) ∧ quad C W (slope s C h W) = h := by
  have he : -slope s C h W * W = (phase s C h W:R5 s) := by
    rw [slope,neg_mul_eq_neg_mul,neg_neg,mul_assoc,ZMod.inv_mul_of_unit _ (unit_nat s hw),mul_one]
  refine ⟨he,?_⟩
  rw [quad,he,phase_eq s C h hw,mul_comm (C:R5 s),mul_assoc,ZMod.mul_inv_of_unit _ (unit_nat s hc),mul_one]

theorem slope_unit {C W h : ℕ} (hc : ¬5 ∣ C) (hw : ¬5 ∣ W) (hh : ¬5 ∣ h) (s : ℕ) :
    IsUnit (slope s C h W) := by
  have hi : IsUnit (W:R5 s)⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ (unit_nat s hw))
  rw [slope,phase,ZMod.natCast_zmod_val]
  exact (((unit_nat s hc).mul (unit_nat s hh)).mul hi).neg.mul hi

theorem complete_word {l k C W : ℕ} (hl : 1 ≤ l) (hc : ¬5 ∣ C) (hw : ¬5 ∣ W)
    (x : ℝ) (P : Finset (R5 l)) :
    (5:ℝ)^k * (∑ h ∈ unitsIn l, if slope l C h W ∈ P then
        liftAbs (l+k) (x + phase (l+k) C h W) else 0) ≤
      100 * ∑ θ : R5 (l+k), if down l k θ ∈ P then
        kernel l k (quad C W θ) * linear x W θ else 0 := by
  let f := fun θ : R5 (l+k) => if down l k θ ∈ P then
    kernel l k (quad C W θ) * linear x W θ else 0
  let u := fun h => slope (l+k) C h W
  have hn (h : ℕ) (hh : h ∈ unitsIn l) : h < 5^(l+k) := by
    obtain ⟨hm,h₅⟩ := mem_filter.mp hh
    have := (mem_Icc.mp hm).2
    exact lt_of_lt_of_le (lt_of_le_of_ne this (fun he => h₅ (he ▸ dvd_pow_self 5 (by omega : l ≠ 0))))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hi : Set.InjOn u ↑(unitsIn l) := by
    intro h hh j hj he
    have hh' : (h:R5 (l+k)) = j :=
      (recover hc hw _ h).2.symm.trans ((congrArg (quad C W) he).trans (recover hc hw _ j).2)
    exact ((ZMod.natCast_eq_natCast_iff ..).mp hh').eq_of_lt_of_lt (hn h hh) (hn j hj)
  have hs : ∑ h ∈ unitsIn l, f (u h) ≤ ∑ θ, f θ := by
    rw [← sum_image hi]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro θ _ _
    unfold f
    split
    · exact mul_nonneg (kernel_nonneg ..) (linear_nonneg ..)
    · exact le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 100))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hd : down l k (u h) = slope l C h W :=
    reduce_slope (Nat.le_add_right _ _) hw (ZMod.natCast_zmod_val (u h))
  unfold f
  rw [hd]
  split
  · rw [linear,if_pos (slope_unit hc hw (mem_filter.mp hh).2 _),
      show u h = _ from rfl,(recover hc hw _ h).1,(recover hc hw _ h).2,
      ZMod.val_cast_of_lt (show phase (l+k) C h W < 5^(l+k) from ZMod.val_lt _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_interval l k (mem_Icc.mp (mem_filter.mp hh).1).2)
      (lift_nonneg ..)
  · simp

theorem complete {l k J C : ℕ} (hl : 1 ≤ l) (hc : ¬5 ∣ C)
    (x : ℝ) (P : Finset (R5 l)) :
    partialSum l (l+k) J C x P ≤ 100 / 5^l *
      ∑ a ∈ P, (avg l k (base (l+k) J x) a + avg l k (twist l k J C x) a) := by
  let f := fun θ : R5 (l+k) => base (l+k) J x θ + twist l k J C x θ
  have he (θ : R5 (l+k)) :
      f θ = ∑ W ∈ lowerWords (l+k) J, kernel l k (quad C W θ) * linear x W θ := by
    unfold f base twist
    rw [← sum_add_distrib]
    refine sum_congr rfl fun W _ => ?_
    ring
  have hh (θ : R5 (l+k)) :
      (if down l k θ ∈ P then f θ else 0) = ∑ W ∈ lowerWords (l+k) J,
        if down l k θ ∈ P then kernel l k (quad C W θ) * linear x W θ else 0 := by
    split <;> simp_all only [sum_const_zero]
  simp_rw [← avg_add]
  rw [avg_sum,partialSum,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simp only [f] at hh
  simp_rw [hh]
  rw [mul_div_assoc',div_mul_cancel₀ _ (by positivity),le_div_iff₀ (by positivity)]
  rw [sum_comm (s := unitsIn l),sum_comm (s := univ),mul_comm _ ((5:ℝ)^k),mul_sum,mul_sum]
  exact sum_le_sum fun W hw => complete_word hl hc (mem_filter.mp hw).2 x P

end
end CountingV3.Completion
