module

public import CountingV3.Lift

@[expose] public section


/-! Splitting translated lower words and changing the reciprocal frequency.
All congruences use natural representatives, also for the slope. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 800000

theorem lower_sum (s J : ℕ) (g : ℕ → ℝ) :
    ∑ W ∈ lowerWords s J, g W =
      ∑ w ∈ fiber s (-(J:ℤ)), if ¬ 5 ∣ J+w then g (J+w) else 0 := by
  rw [lowerWords,sum_filter,sum_image]
  exact fun _ _ _ _ h => Nat.add_left_cancel h

theorem lower_split {s : ℕ} (hs : 0 < s) (j J : ℕ) :
    ∃ U : ℕ → ℤ, ∀ g : ℕ → ℝ,
      ∑ W ∈ lowerWords (s+j) J, g W =
        ∑ W ∈ lowerWords s J, ∑ V ∈ fiber j (U W), g (W+10^s*V) := by
  obtain ⟨U,hU⟩ := fiber_split s j (-(J:ℤ))
  refine ⟨fun W => U (W-J),fun g => ?_⟩
  let f := fun w => if ¬ 5 ∣ J+w then g (J+w) else 0
  rw [lower_sum,lower_sum]
  have h := hU (fun w => ↑(f w))
  simp only [← Complex.ofReal_sum,Complex.ofReal_inj] at h
  refine h.trans (sum_congr rfl fun w _ => ?_)
  simp only [Nat.add_sub_cancel_left]
  have hd (V : ℕ) : 5 ∣ 10^s*V := dvd_mul_of_dvd_left
    (dvd_pow (by decide : 5 ∣ 10) hs.ne') _
  have he (V : ℕ) : 5 ∣ J+w+10^s*V ↔ 5 ∣ J+w := by have := hd V; omega
  simp only [f,← add_assoc,he]
  split <;> simp_all only [sum_const_zero]

def phase (s C h W : ℕ) := ((C:ZMod (5^s))*h*(W:ZMod (5^s))⁻¹).val

theorem unit_nat (s : ℕ) {W : ℕ} (hw : ¬ 5 ∣ W) : IsUnit (W:ZMod (5^s)) :=
  (ZMod.isUnit_iff_coprime W _).mpr
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr hw).symm.pow_right _)

theorem val_unit {s : ℕ} (hs : 0 < s) {u : ZMod (5^s)} (hu : IsUnit u) : ¬5 ∣ u.val := by
  have h : IsUnit (u.val:ZMod (5^s)) := by rwa [ZMod.natCast_zmod_val]
  have hc := (ZMod.isUnit_iff_coprime ..).mp h
  exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
    (hc.symm.of_dvd_left (dvd_pow_self 5 hs.ne'))

theorem phase_eq (s C h : ℕ) {W : ℕ} (hw : ¬ 5 ∣ W) :
    (phase s C h W:ZMod (5^s))*W = (C:ZMod (5^s))*h := by
  rw [phase,ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit _ (unit_nat s hw),mul_one]

theorem reduce_phase {s n : ℕ} (hs : s ≤ n) (C h : ℕ) {W : ℕ} (hw : ¬5 ∣ W) :
    (phase n C h W:ZMod (5^s)) = phase s C h W := by
  apply (unit_nat s hw).mul_right_cancel
  rw [phase_eq _ _ _ hw]
  have h₀ := congrArg (ZMod.castHom (pow_dvd_pow 5 hs) (ZMod (5^s))) (phase_eq n C h hw)
  simpa only [map_mul,map_natCast] using h₀

/-- The slope depends only on the prefix modulo 5^l and the frequency. -/
def slope (l C h W : ℕ) : ZMod (5^l) := -(phase l C h W : ZMod (5^l)) * (W:ZMod (5^l))⁻¹

theorem affine_phase {s j C h W : ℕ} (hs : 0 < s) (hj : j ≤ s)
    (hc : ¬5 ∣ C) (hh : ¬5 ∣ h) (hw : ¬5 ∣ W) :
    ∃ a : ℕ, ¬5 ∣ a ∧ (a:ZMod (5^(s+j))) = slope (s+j) C h W ∧ ∀ V : ℕ, (phase (s+j) C h (W+10^s*V) : ZMod (5^(s+j))) =
      ↑(phase (s+j) C h W + 10^s*(a*V)) := by
  let n := s+j
  let p := phase n C h W
  let a := -(p:ZMod (5^n)) * (W:ZMod (5^n))⁻¹
  have hu := unit_nat n hw
  have hi : IsUnit (W:ZMod (5^n))⁻¹ :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu)
  have hp : IsUnit (p:ZMod (5^n)) := by
    rw [show p = phase n C h W by rfl,phase,ZMod.natCast_zmod_val]
    exact ((unit_nat _ hc).mul (unit_nat _ hh)).mul hi
  refine ⟨a.val,val_unit (show 0 < n by unfold n; omega) (hp.neg.mul hi),ZMod.natCast_zmod_val a,fun V => ?_⟩
  have hd : 5 ∣ 10^s*V := dvd_mul_of_dvd_left (dvd_pow (by decide : 5 ∣ 10) hs.ne') _
  have hw' : ¬ 5 ∣ W + 10^s*V := by omega
  have hz : (10:ZMod (5^n))^s * 10^s = 0 := by
    rw [← pow_add,← Nat.cast_ofNat (n := 10),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow 5 (show n ≤ s+s by unfold n; omega)).trans
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  have he : a*(W:ZMod (5^n)) = -p := by
    unfold a
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  apply (unit_nat n hw').mul_right_cancel
  rw [phase_eq _ _ _ hw',← phase_eq n C h hw]
  change (p:ZMod (5^n))*W = ↑(p+10^s*(a.val*V)) * ↑(W+10^s*V)
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination -(10:ZMod (5^n))^s*V*he - a*(V:ZMod (5^n))^2*hz

end
end CountingV3
