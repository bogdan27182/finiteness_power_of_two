import EvenPowerDigits.ClassSize
import EvenPowerDigits.Fourier

/-! From the completed character sum estimate to the relative error.
The main and short versions use rational upper bounds for the fourth root
g, its square root, and the per-digit growth of the test. -/

namespace EvenPowerDigits

open Finset Filter

theorem InGroup.split {i : ℕ} {F : ℤ} (hf : InGroup i F) :
    ∃ (v : ℕ) (U : ℤ), (v = 2*i ∨ v = 2*i+1) ∧ ¬ 5 ∣ U ∧ F = 5^v * U := by
  obtain ⟨z,hz,rfl⟩ := hf
  have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hn : ¬ (5:ℤ) ∣ 4^i := fun h => (by decide : ¬(5:ℤ) ∣ 4) (hp.dvd_of_dvd_pow h)
  have he : (100:ℤ)^i = 5^(2*i) * 4^i := by rw [pow_mul, ← mul_pow]; norm_num
  by_cases h : 5 ∣ z
  · obtain ⟨k,rfl⟩ := h
    have hk : ¬5 ∣ k := by omega
    refine ⟨2*i+1, 4^i*k, Or.inr rfl, fun h => (hp.dvd_or_dvd h).elim hn hk, ?_⟩
    rw [he, pow_succ]
    ring
  · exact ⟨2*i, 4^i*z, Or.inl rfl, fun hd => (hp.dvd_or_dvd hd).elim hn h,
      by rw [he, mul_assoc]⟩

/-- Single-frequency estimate after completion, with q = w-v and a free
constant phase. No test polynomial or coefficient mass enters this statement. -/
def ClassCancellation (g : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    let w := (l+1)/2
    ∀ v < w, ∀ U : ℤ, ¬ 5 ∣ U → ∀ u : ℝ,
      |∑ m ∈ lowerClass l τ a,
          Real.cos (2 * Real.pi * ((5^v * U : ℤ) : ℝ) * (2^m / 10^topIndex (l+1)) + u)| ≤
        C * w * 2.500012^w * (6/5)^v * g^((w-v)/2)

/-- The rational estimates needed for the two choices of test length. -/
structure Decay (height : ℕ → ℕ) (g t b : ℝ) : Prop where
  pos : 0 < g
  small : g ≤ 1
  ratio : (6/5)^2 ≤ 2*g
  root : g ≤ t^2
  tpos : 0 < t
  bpos : 0 < b
  rate : 2.500012 * t * b / 2.499988 < 1
  length : ∀ J i : ℕ, i < height J → 2*i+1 < J/2
  mass : ∀ J : ℕ, 3.295^(height J) ≤ b^(J/2)

theorem full_decay : Decay fullHeight 0.86661 0.93092 1.07417 := by
  constructor
  all_goals try solve | norm_num
  · unfold fullHeight
    omega
  · intro J
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (50:ℕ) ≠ 0 by decide)).mp ?_
    rw [← pow_mul, ← pow_mul, mul_comm (J/2), pow_mul _ _ (J/2)]
    refine le_trans (b := ((3.295:ℝ)^3)^(J/2)) ?_
      (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    rw [← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold fullHeight
    omega

theorem short_decay : Decay shortHeight 0.88593 0.94124 1.06144 := by
  constructor
  all_goals try solve | norm_num
  · unfold shortHeight
    omega
  · intro J
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (20:ℕ) ≠ 0 by decide)).mp ?_
    rw [← pow_mul, ← pow_mul, mul_comm (J/2), pow_mul _ _ (J/2)]
    refine le_trans (b := (3.295:ℝ)^(J/2)) ?_
      (pow_le_pow_left₀ (by positivity) (by norm_num) _)
    refine pow_le_pow_right₀ (by norm_num) ?_
    unfold shortHeight
    omega

theorem fourth_root_ceilings :
    (1.41:ℝ) / 2.500012 ≤ 0.86661^4 ∧ (1.54:ℝ) / 2.500012 ≤ 0.88593^4 := by
  norm_num

/-- Translate the fourth-moment rate in the paper to a rational upper bound. -/
theorem ClassCancellation.of_fourth_root {ρ g : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g)
    (hb : ρ / 2.500012 ≤ g^4)
    (hs : ClassCancellation ((ρ / 2.500012) ^ (1/4:ℝ))) : ClassCancellation g := by
  have hr : (ρ / 2.500012) ^ (1/4:ℝ) ≤ g := by
    refine (pow_le_pow_iff_left₀ (by positivity) hg (show (4:ℕ) ≠ 0 by decide)).mp ?_
    rw [show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    exact hb
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro τ a ha w v hv U hU u
  exact (hl τ a ha v hv U hU u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity))

namespace Decay

variable {height : ℕ → ℕ} {g t b : ℝ}

/-- The extra factor g² handles both floor functions and the first odd
power of five in the frequency. -/
theorem group (d : Decay height g t b) {i w v : ℕ} (hv : v ≤ 2*i+1) :
    (6/5:ℝ)^v * g^((w-v)/2) * g^2 ≤ (6/5) * 2^i * t^w := by
  have hg := d.pos
  have ht := d.tpos
  calc
    _ ≤ (6/5:ℝ)^(2*i+1) * g^((w-v)/2) * g^2 := by
      gcongr
      norm_num
    _ ≤ (2*g)^i * (6/5) * g^((w-v)/2) * g^2 := by
      rw [pow_succ, pow_mul]
      gcongr
      exact d.ratio
    _ = (6/5) * 2^i * g^(i+(w-v)/2+2) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    _ ≤ (6/5) * 2^i * g^(w/2+1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le d.small (by omega))
        (by positivity)
    _ ≤ (6/5) * 2^i * t^w := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := pow_le_pow_of_le_one hg.le d.small (show w ≤ (w/2+1)*2 by omega)
      rw [pow_mul] at h
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp ?_
      rw [← pow_mul t, mul_comm w 2, pow_mul]
      exact h.trans (pow_le_pow_left₀ hg.le d.root _)


theorem scale (d : Decay height g t b) :
    ∃ D : ℝ, 0 < D ∧ ∀ J : ℕ,
      let w := J/2
      (w:ℝ) * 2.500012^w * t^w * 3.295^(height J) ≤ D * 2.499988^w := by
  have ht := d.tpos
  have hb := d.bpos
  let R := 2.500012 * t * b / 2.499988
  obtain ⟨D,hD⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by unfold R; positivity : 0 ≤ R) d.rate).bddAbove_range
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun J => ?_⟩
  let w := J/2
  have h : (w:ℝ)^1 * R^w ≤ max 1 D := (hD (Set.mem_range_self w)).trans (le_max_right _ _)
  rw [pow_one] at h
  calc
    _ ≤ (w:ℝ) * 2.500012^w * t^w * b^w :=
      mul_le_mul_of_nonneg_left (d.mass J) (by positivity)
    _ = (w * R^w) * 2.499988^w := by
      unfold R
      rw [div_pow, mul_pow, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem frequency (d : Decay height g t b)
    (hw : ∀ j u, (1 / 4294967296 : ℝ) * 2.499988^j ≤ (f j u : ℝ))
    (hs : ClassCancellation g) : FrequencyBound height := by
  obtain ⟨C,hC,h⟩ := hs
  obtain ⟨D,hD,hh⟩ := d.scale
  have hg := d.pos
  have ht := d.tpos
  refine ⟨C * (6/5) * D * 4294967296 / g^2, by positivity, ?_⟩
  filter_upwards [h] with l hl
  intro τ a ha i hi F hf u
  by_cases hne : (lowerClass l τ a).Nonempty
  · have hlo := class_lower_of_words hw hne
    obtain ⟨v,U,hv,hU,rfl⟩ := hf.split
    let w := (l+1)/2
    have hv' : v ≤ 2*i+1 := by omega
    refine le_trans (hl τ a ha v (lt_of_le_of_lt hv' (d.length _ _ hi)) U hU u) ?_
    have h₁ := d.group (w := w) hv'
    have h₂ : (w:ℝ) * 2.500012^w * t^w * 3.295^(height (l+1)) ≤
        D * (4294967296 * (lowerClass l τ a).card) :=
      (hh (l+1)).trans (mul_le_mul_of_nonneg_left hlo hD.le)
    let B := (3.295:ℝ)^(height (l+1))
    have hB : 0 < B := by unfold B; positivity
    apply le_of_mul_le_mul_right _ (show 0 < g^2 * B by positivity)
    calc
      _ = (C * w * 2.500012^w * B) * ((6/5)^v * g^((w-v)/2) * g^2) := by
        dsimp only [w]
        ring
      _ ≤ (C * w * 2.500012^w * B) * ((6/5) * 2^i * t^w) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (C * (6/5) * 2^i) * (w * 2.500012^w * t^w * 3.295^(height (l+1))) := by
        unfold B
        ring
      _ ≤ (C * (6/5) * 2^i) * (D * (4294967296 * (lowerClass l τ a).card)) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by unfold B; field_simp
  · simp [not_nonempty_iff_eq_empty.mp hne]

end Decay

end EvenPowerDigits
