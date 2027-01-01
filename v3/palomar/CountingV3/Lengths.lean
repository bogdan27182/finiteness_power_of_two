module

public import CountingV3.Extension

@[expose] public section


/-! Block lengths in Section 4. Work with the integral lengths throughout.
The rounding loss in the exponent is at most two. -/
namespace CountingV3
noncomputable section
open Real
set_option maxHeartbeats 1500000

def firstLog (l k : ℕ) (u y : ℝ) :=
  ((l:ℝ)+k)*log 3.95541 - (1-1/u)*y*l

def errorLog (l k : ℕ) (y : ℝ) :=
  ((l:ℝ)-k)*log 3.27045 + k*(log 3.95541 + log 4.7163) - y*l/2

def affineLog (l j : ℕ) (b v y : ℝ) :=
  min (j*log b) (j*log 4.17643 + l*(y/v))

theorem listed_range {b u v : ℝ} (h : listed b u v) :
    4.17643 ≤ b ∧ b ≤ 5 ∧ 2 ≤ u := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num

theorem fraction_range {u y : ℝ} (hu : 2 ≤ u) (hy : 0 ≤ y) :
    0 ≤ fraction u y ∧ fraction u y ≤ 0.55 := by
  have hw : 0 < log 4.7163 - log 3.27045 := by linarith only [log4716300.1,log3270450.2]
  have hh : 1/u ≤ (1:ℝ)/2 := one_div_le_one_div_of_le (by norm_num) hu
  refine ⟨le_max_left _ _,max_le (by norm_num) ((div_le_iff₀ hw).mpr ?_)⟩
  have ht := mul_nonneg (by linarith : 0 ≤ 1-1/u-1/2) hy
  linarith only [ht,log3955410.2,log3270450.1,log4716300.1]

def extra (l : ℕ) (u y : ℝ) := ⌊fraction u y * l⌋₊

theorem length_split (l : ℕ) {u y : ℝ} (hu : 2 ≤ u) (hy : 0 ≤ y) :
    extra l u y ≤ l ∧ ∃ s ≤ l, places l = l+extra l u y+l+l+s := by
  obtain ⟨hd,hd'⟩ := fraction_range hu hy
  have he : (extra l u y:ℝ) ≤ fraction u y * l := Nat.floor_le (by positivity)
  have he' := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) l)
  have hc : extra l u y ≤ l := by
    exact_mod_cast show (extra l u y:ℝ) ≤ l by linarith [Nat.cast_nonneg (α := ℝ) l]
  have ht : l+extra l u y+l+l ≤ places l := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) l]
  have ht' : places l ≤ 4*l := by
    exact_mod_cast show (places l:ℝ) ≤ 4*l by
      linarith only [(places_floor l).1,Nat.cast_nonneg (α := ℝ) l]
  exact ⟨hc,places l-(l+extra l u y+l+l),by omega,by omega⟩

theorem projected_le {l k : ℕ} {u y : ℝ} (hk : k = extra l u y) (hk' : k ≠ 0) :
    errorLog l k y ≤ firstLog l k u y := by
  have hw : 0 < log 4.7163 - log 3.27045 := by linarith only [log4716300.1,log3270450.2]
  have hh : (k:ℝ) ≤ fraction u y * l := by
    rw [hk]
    exact Nat.floor_le (mul_nonneg (le_max_left _ _) (by positivity))
  have hd : 0 < fraction u y := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hh) (by positivity)
  rw [fraction,max_eq_right (by
    unfold fraction at hd
    exact le_of_not_gt fun h => (not_lt_of_ge (max_le le_rfl h.le)) hd)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hw] at hh
  unfold errorLog firstLog
  linarith only [hh]

theorem rounded_score {l s : ℕ} {b u v y : ℝ} (h : listed b u v)
    (hlen : places l = l+extra l u y+l+l+s) :
    affineLog l s b v y + affineLog l l b v y + affineLog l l b v y +
      firstLog l (extra l u y) u y ≤ 2 + l * score b u v y (fraction u y) := by
  obtain ⟨hb,hb',_⟩ := listed_range h
  have h₀ : 0 ≤ log 4.17643 := log_nonneg (by norm_num)
  have h₁ := log_le_log (by norm_num) hb
  have h₂ : log b ≤ 2 := (log_le_log (by linarith) hb').trans (by linarith only [log5000000.2])
  have ha : 0 < log 3.95541 := log_pos (by norm_num)
  have hd := log_le_log (by norm_num : (0:ℝ) < 3.95541) (by norm_num : (3.95541:ℝ) ≤ 4.17643)
  have hf := (places_floor l).1
  rw [hlen] at hf
  push_cast at hf
  have hk : fraction u y * l < (extra l u y:ℝ)+1 := Nat.lt_floor_add_one _
  have bound (z : ℝ) (hz : log 4.17643 ≤ z) (hz' : z ≤ 2) :
      s*z + extra l u y*log 3.95541 ≤
        (3.82255-3-fraction u y)*l*z + fraction u y*l*log 3.95541 + 2 := by
    linarith only [mul_le_mul_of_nonneg_right hf (h₀.trans hz),
      mul_le_mul_of_nonneg_right hk.le (sub_nonneg.mpr (hd.trans hz)),hz',ha]
  have hs₁ := bound (log b) h₁ h₂
  have hs₂ := bound (log 4.17643) le_rfl (h₁.trans h₂)
  have full : affineLog l l b v y ≤ l*log 4.17643 + l*(y/v) := min_le_right _ _
  have last₁ : affineLog l s b v y ≤ s*log b := min_le_left _ _
  have last₂ : affineLog l s b v y ≤ s*log 4.17643 + l*(y/v) := min_le_right _ _
  unfold firstLog score
  rcases le_total 0 (y/v-(3.82255-3-fraction u y)*(log b-log 4.17643)) with ht|ht
  · rw [min_eq_left ht]
    linarith only [hs₁,full,last₁]
  · rw [min_eq_right ht]
    linarith only [hs₂,full,last₂]

end
end CountingV3
