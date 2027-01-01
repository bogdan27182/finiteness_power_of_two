module

public import EvenPowerDigits.Progressions

@[expose] public section


/-! A direct lower bound for each nonempty class. Freeze its low s digits,
lift each admissible w-digit word using the complete period, and recover
the word by division. This step does not use a quadratic expansion. -/

namespace EvenPowerDigits

open Finset

theorem upper_digits_congr {x y : ℤ} {s w : ℕ}
    (hc : x ≡ y [ZMOD 10^(s+w)]) :
    x / 10^s ≡ y / 10^s [ZMOD 10^w] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hc
  have he : y = x + 10^s * (10^w * k) := by
    rw [← mul_assoc, ← pow_add, ← hk]
    ring
  rw [he, Int.add_mul_ediv_left _ _ (by positivity)]
  exact (show (x/10^s + 10^w*k) % 10^w = x/10^s % 10^w from
    Int.add_mul_emod_self_left _ _ _).symm

theorem fiber_le_class {l a s w : ℕ} {τ : ℤ} (hs : 0 < s) (hj : s+w = l+1) (hwlen : w = (l+1)/2)
    (hne : (lowerClass l τ a).Nonempty) :
    ∃ u : ℤ, (fiber w u).card ≤ (lowerClass l τ a).card := by
  classical
  obtain ⟨m,hm⟩ := hne
  obtain ⟨ht,ha⟩ := mem_filter.mp hm
  obtain ⟨hw,hp⟩ := mem_filter.mp ht
  have hm' : l+1 ≤ m := le_trans (Nat.lt_pow_self (by decide : 1 < 5)) (mem_Ico.mp hw).1
  let u := ((2:ℤ)^m - τ) / 10^s
  refine ⟨u, card_le_card_of_surjOn
    (fun n => ending w (((2:ℤ)^n - τ) / 10^s)) ?_⟩
  intro X hx
  obtain ⟨hx, hd⟩ := mem_filter.mp hx
  let z := (2:ℤ)^m + 10^s * ((X:ℤ) - u)
  have hz : z ≡ 2^m [ZMOD 10^s] := Int.add_mul_emod_self_left _ _ _
  have h2 : (2:ℤ)^(l+1) ∣ z := by
    refine dvd_add (pow_dvd_pow _ hm') ?_
    rw [← hj, pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide) _) hd
  have h5 : ¬ (5:ℤ) ∣ z := by
    have h5m : ¬ (5:ℤ) ∣ 2^m := by
      intro h
      have h' : (5:ℕ) ∣ 2^m := by exact_mod_cast h
      exact (by decide : ¬(5:ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h')
    exact mt (hz.of_dvd ((by decide : (5:ℤ) ∣ 10).trans (dvd_pow_self _ hs.ne'))).dvd_iff.mp h5m
  obtain ⟨n,hn,hc⟩ := realize_congr l h2 h5
  have hlow : (2:ℤ)^n ≡ 2^m [ZMOD 10^s] :=
    (hc.of_dvd (pow_dvd_pow _ (by omega))).trans hz
  have hhigh : ((2:ℤ)^n - τ) / 10^s ≡ X [ZMOD 10^w] := by
    rw [← hj] at hc
    have h := upper_digits_congr (hc.sub_right τ)
    have he : (z - τ) / 10^s = X := by
      unfold z
      rw [add_sub_right_comm, Int.add_mul_ediv_left _ _ (by positivity)]
      unfold u
      ring
    rwa [he] at h
  refine ⟨n,mem_filter.mpr ⟨mem_filter.mpr ⟨hn, ?_⟩, ?_⟩, ?_⟩
  · intro i hi
    by_cases h : i < s
    · rw [digit_congr h (hlow.sub_right τ)]
      exact hp i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hj' : j < w := by have := mem_range.mp hi; omega
    rw [pow_add, ← Int.ediv_ediv_of_nonneg (by positivity), digit_congr hj' hhigh]
    exact (passes_nat _ _).mpr (mem_filter.mp hx).2 j (mem_range.mpr hj')
  · have hn' : l+1 ≤ n := le_trans (Nat.lt_pow_self (by decide : 1 < 5)) (mem_Ico.mp hn).1
    have h10 : 2^n ≡ 2^m [MOD 10^s] := by
      apply Int.natCast_modEq_iff.mp
      simpa using hlow
    have he : s - 1 + 1 = s := by omega
    have hper := (endings (s-1) n m (by omega) (by omega)).mp (by rwa [he])
    have hmod : 4*5^(s-1) = classModulus l := by
      unfold classModulus
      congr 2
      omega
    rw [hmod] at hper
    exact Eq.trans hper ha
  · have hlt : X < 10^w := mem_range.mp (mem_filter.mp hx).1
    dsimp only [ending]
    rw [show (((2:ℤ)^n - τ) / 10^s) % 10^w = (X:ℤ) % 10^w from hhigh,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt), Int.toNat_natCast]

theorem class_lower_of_words
    (hw : ∀ j u, (1 / 4294967296 : ℝ) * 2.499988^j ≤ (f j u : ℝ))
    {l a : ℕ} {τ : ℤ} (hne : (lowerClass l τ a).Nonempty) :
    (2.499988:ℝ)^((l+1)/2) ≤ 4294967296 * (lowerClass l τ a).card := by
  obtain ⟨u,hu⟩ := fiber_le_class (s := (l+1)-(l+1)/2) (w := (l+1)/2)
    (by omega) (by omega) rfl hne
  have h := hw ((l+1)/2) u
  rw [f_eq_card] at h
  push_cast at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr hu
  linarith

end EvenPowerDigits
