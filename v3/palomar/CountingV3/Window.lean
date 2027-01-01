module

public import CountingV3.Fourier

@[expose] public section


namespace CountingV3
noncomputable section
open Real Filter Finset EvenPowerDigits EvenPowerDigits.Lift
open scoped Classical

/-- A fixed loss of twelve base-five places leaves all the phases in the first
sixth of a turn, even after both floors and removal of the factor four. -/
theorem geometry {p X : ℝ} (hp : 3 ≤ p) (hp' : p ≤ 4) (hx : (5:ℝ)^84 ≤ X) :
    0 < t p X ∧ 12 ≤ L p X ∧
    ∀ j ∈ Icc 1 ⌊X⌋₊, 6 * 5^(L p X-12) * j ≤ 5^(2*t p X-1) := by
  have hx' : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have h₀ : 0 < 2*p-1 := by linarith
  have hL : 12 ≤ L p X := by
    apply Nat.le_floor
    rw [le_div_iff₀ h₀]
    have h₁ := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 5) hx').mpr
      (show (5:ℝ)^((84:ℕ):ℝ) ≤ X by rwa [rpow_natCast])
    push_cast at h₁ ⊢
    linarith
  have ht : 1 ≤ t p X := Nat.le_floor (by
    have hl : (12:ℝ) ≤ L p X := by exact_mod_cast hL
    push_cast
    nlinarith)
  refine ⟨ht,hL,fun j hj => ?_⟩
  have hu : logb 5 X < ((L p X:ℝ)+1)*(2*p-1) :=
    (div_lt_iff₀ h₀).mp (Nat.lt_floor_add_one _)
  have hv : p*L p X < (t p X:ℝ) + 1 := Nat.lt_floor_add_one _
  have hxj : (j:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans (Nat.floor_le hx'.le)
  have hex : (2:ℝ) + ↑(L p X - 12) + logb 5 X ≤ ↑(2*t p X-1 : ℕ) := by
    rw [Nat.cast_sub hL,Nat.cast_sub (by omega : 1 ≤ 2*t p X)]
    push_cast
    linarith
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5) hex
  rw [rpow_add (by norm_num),rpow_add (by norm_num),rpow_natCast,rpow_natCast,
      rpow_logb (by norm_num) (by norm_num) hx'] at h
  have ht' : (6:ℝ) * 5^(L p X - 12) * j ≤ 5^(2*t p X-1) := by
    refine le_trans ?_ h
    gcongr
    norm_num
  exact_mod_cast ht'

def early (s a : ℕ) (b : ℤ) (j : ℕ) := b + (a:ℤ)*j ≤ 2*(s:ℤ)

theorem early_count {a : ℕ} (ha : 1 ≤ a) (s m : ℕ) (X : ℝ) (b : ℤ) (T : Finset ℕ) :
    ((hits (2*s) X a m b T).filter (early s a b)).card ≤ 2*s := by
  conv_rhs => rw [show 2*s = (Icc 1 (2*s)).card by simp]
  apply card_le_card_of_injOn (fun j : ℕ => (b + (a:ℤ)*j).toNat)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    have h₃ := (mem_filter.mp h₁).2.1
    unfold early at h₂
    change (b+(a:ℤ)*j).toNat ∈ Icc 1 (2*s)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  intro i hi j hj he
  have h₁ := (mem_filter.mp (mem_filter.mp hi).1).2.1
  have h₂ := (mem_filter.mp (mem_filter.mp hj).1).2.1
  have h' : (a:ℤ) * i = (a:ℤ) * j := by dsimp at he; omega
  exact_mod_cast (mul_left_cancel₀ (by omega : (a:ℤ) ≠ 0) h')

theorem late_count {s a m N : ℕ} {X : ℝ} (hs : 0 < s) (hm : ¬5 ∣ m) (hn : 0 < N)
    (hN : ∀ j ∈ Icc 1 ⌊X⌋₊, 6*N*j ≤ 5^(2*s-1))
    (b : ℤ) {D : ℤ} (hD : D*a ≡ 1 [ZMOD 5^(2*s-1)])
    {T : Finset ℕ} (hT : T ⊆ range (2*s)) :
    ∃ B : ℤ, (((hits (2*s) X a m b T).filter (fun j => ¬ early s a b j)).card:ℝ) * N ≤
      8 * ∑ i ∈ range N, ‖coeff (pairs s (shift T)) (phaseIndex s (shift T) D B) (2*s-1) i‖ := by
  obtain ⟨z,hz⟩ := absorb hs hm
  refine ⟨b-1+z,localization hn _ _ _ ?_⟩
  intro j hj
  obtain ⟨hj,hl⟩ := mem_filter.mp hj
  obtain ⟨hX,hj',he⟩ := mem_filter.mp hj
  refine ⟨hN j hX,?_⟩
  unfold early at hl
  have hh : 2*s < (b+(a:ℤ)*j).toNat := by omega
  obtain ⟨r,hr,hi⟩ := cycle_hit hs hh (hz _ hh) hT he
  refine ⟨r,hr,?_⟩
  have h := Int.natCast_modEq_iff.mpr (hi.of_dvd
    (by unfold period; exact dvd_mul_left _ _ : 5^(2*s-1) ∣ period (2*s)))
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  have h' := (h.sub_right (b-1+z)).mul_left D
  rw [show (↑((b+↑a*↑j).toNat-1+z) : ℤ) - (b-1+z) = (a:ℤ)*j by omega,← mul_assoc] at h'
  exact h'.trans (by simpa using hD.mul_right j)

end
end CountingV3
