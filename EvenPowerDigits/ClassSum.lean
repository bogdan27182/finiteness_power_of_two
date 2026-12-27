module

public import EvenPowerDigits.Lifting

@[expose] public section


/-! Reindex an entire nonempty suffix class by the upper decimal word X.
This uses X directly in place of the quotient (X-v)/2^w. -/

namespace EvenPowerDigits.Lift

open Finset

theorem window_large {l : ℕ} (hl : 1 ≤ l) : 2*(l+1) ≤ 5^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

theorem passes_split {s w : ℕ} {z : ℤ} :
    passes (range (s+w)) z ↔ passes (range s) z ∧ passes (range w) (z / 10^s) := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi; omega)), ?_⟩
    intro j hj
    rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
    exact h _ (mem_range.mpr (by have := mem_range.mp hj; omega))
  · rintro ⟨h,h'⟩ i hi
    by_cases hlt : i < s
    · exact h i (mem_range.mpr hlt)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
    rw [pow_add, ← Int.ediv_ediv_of_nonneg (by positivity)]
    exact h' _ (mem_range.mpr (by have := mem_range.mp hi; omega))

private theorem param_inj {w : ℕ} {L V : ℤ} (hL : ¬5 ∣ L)
    {X Y : ℕ} (hX : X ∈ fiber w V) (hY : Y ∈ fiber w V)
    (he : param w L V X = param w L V Y) : X = Y := by
  obtain ⟨hx,hx'⟩ := mem_filter.mp hX
  obtain ⟨hy,hy'⟩ := mem_filter.mp hY
  have hc : L*((X:ℤ)-V) ≡ L*((Y:ℤ)-V) [ZMOD 5^w] :=
    (param_congr w L V X).symm.trans (he ▸ param_congr w L V Y)
  apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp (mem_filter.mp hx).1)
    (mem_range.mp (mem_filter.mp hy).1)
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat, show (10:ℤ) = 2*5 by decide, mul_pow]
  apply ((prime5.coprime_iff_not_dvd.mpr (by decide : ¬ (5:ℤ) ∣ 2)).symm.pow_left.pow_right).mul_dvd
  · simpa using dvd_sub hy' hx'
  · apply (prime5.coprime_iff_not_dvd.mpr hL).pow_left.dvd_of_dvd_mul_left
    have := Int.modEq_iff_dvd.mp hc
    rwa [← mul_sub, sub_sub_sub_cancel_right] at this

theorem sum_class {l s w a : ℕ} {τ : ℤ} (hl : 1 ≤ l)
    (hj : s+w = l+1) (hw : w = (l+1)/2) (hne : (lowerClass l τ a).Nonempty) :
    ∃ (m : ℕ) (H L V : ℤ), 2*s+w ≤ m ∧ ¬5 ∣ H ∧ ¬5 ∣ L ∧
      (2:ℤ)^period s = 1+5^s*H ∧ ∀ f : ℕ → ℂ,
      ∑ n ∈ lowerClass l τ a, f n =
        ∑ X ∈ fiber w V, f (m + period s * param w L V X) := by
  classical
  have hs : 0 < s := by omega
  have hws : w ≤ s := by omega
  have hmod : classModulus l = period s := by
    unfold classModulus period
    rw [show (l+1)-(l+1)/2 = s by omega]
  obtain ⟨n,hn⟩ := hne
  obtain ⟨ht,ha⟩ := mem_filter.mp hn
  obtain ⟨hnw,hp⟩ := mem_filter.mp ht
  rw [hmod] at ha
  obtain ⟨m,hm,_,_,hmem⟩ := param_window hs hj hnw ha
  have hm' := window_large hl
  have hlen : s+w ≤ m := by omega
  obtain ⟨H,hH,hpow⟩ := period_unit hs
  let V := ((2:ℤ)^m - τ) / 10^s
  let D := (2:ℤ)^(m-s)*H
  have hd : (2:ℤ)^w ∣ D := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨L,hL,hLD⟩ := inverse (unit_mul (unit_two (m-s)) hH) w (by omega)
  have hlo (t : ℕ) : (2:ℤ)^(m + period s*t) ≡ 2^m [ZMOD 10^s] := by
    refine ((shift_congr hws hlen hpow t).of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))).trans ?_
    exact Int.add_mul_emod_self_left _ _ _
  obtain ⟨t₀,_,h₀⟩ := (hmem n).mp ⟨hnw,ha⟩
  have hp' (t : ℕ) : passes (range s) ((2:ℤ)^(m + period s*t) - τ) := by
    intro i hi
    have hc := (hlo t).trans (hlo t₀).symm
    rw [← h₀] at hc
    rw [digit_congr (mem_range.mp hi) (hc.sub_right τ)]
    exact hp i (mem_range.mpr (by have := mem_range.mp hi; omega))
  refine ⟨m,H,L,V,by omega,hH,hL,hpow,fun f => ?_⟩
  symm
  refine sum_bij (fun X _ => m + period s * param w L V X) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro X hX
    obtain ⟨hx,h2⟩ := mem_filter.mp hX
    let t := param w L V X
    have ht : t < 5^w := param_lt _ _ _ _
    obtain ⟨hwin,ha'⟩ := (hmem _).mpr ⟨t,ht,rfl⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hwin,?_⟩,by rwa [hmod]⟩
    rw [← hj, passes_split]
    refine ⟨hp' t, ?_⟩
    have hc := (upper_congr hws hlen hpow t τ).trans
      ((param_iff (V := V) (X := X) ht hd hLD).mpr ⟨h2,rfl⟩).symm
    intro i hi
    rw [digit_congr (mem_range.mp hi) hc]
    exact (passes_nat _ _).mpr (mem_filter.mp hx).2 i hi
  · intro X hX Y hY he
    exact param_inj hL hX hY (Nat.eq_of_mul_eq_mul_left
      (by unfold period; positivity) (Nat.add_left_cancel he))
  · intro k hk
    obtain ⟨ht,ha'⟩ := mem_filter.mp hk
    obtain ⟨hk',hp''⟩ := mem_filter.mp ht
    rw [hmod] at ha'
    obtain ⟨t,ht',rfl⟩ := (hmem k).mp ⟨hk',ha'⟩
    rw [← hj, passes_split] at hp''
    let z := ((2:ℤ)^(m + period s*t) - τ) / 10^s
    have hc := (ending_congr w z).trans (upper_congr hws hlen hpow t τ)
    obtain ⟨h2,he⟩ := (param_iff (V := V) ht' hd hLD).mp hc
    exact ⟨ending w z,mem_filter.mpr ⟨ending_mem_words hp''.2,h2⟩,
      congrArg (fun u => m + period s*u) he.symm⟩

theorem class_card {l a : ℕ} {τ : ℤ} (hl : 1 ≤ l) (hne : (lowerClass l τ a).Nonempty) :
    ∃ V : ℤ, ((lowerClass l τ a).card : ℤ) = f ((l+1)/2) V := by
  obtain ⟨_,_,_,V,_,_,_,_,he⟩ := sum_class (s := l+1-(l+1)/2) hl (by omega) rfl hne
  refine ⟨V,?_⟩
  rw [f_eq_card]
  have hc := he (fun _ => 1)
  simp at hc
  exact_mod_cast hc

end EvenPowerDigits.Lift
