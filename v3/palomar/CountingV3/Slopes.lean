module

public import CountingV3.Extension

@[expose] public section


/-! Section 4. Retain the same set of slopes through every extension.
All sums allow the translation from Section 6. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 800000

theorem slope_prefix {l s : ℕ} (hl : l ≤ s) (C h V : ℕ) {W : ℕ} :
    slope l C h (W+10^s*V) = slope l C h W := by
  have he : (10:ZMod (5^l))^s = 0 := by
    rw [← Nat.cast_ofNat (n := 10),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow 5 hl).trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  simp only [slope,phase,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,he,
    zero_mul,add_zero]

theorem reduce_slope {l n a C h W : ℕ} (hl : l ≤ n) (hw : ¬5 ∣ W)
    (he : (a:ZMod (5^n)) = slope n C h W) : (a:ZMod (5^l)) = slope l C h W := by
  have h₀ : (a:ZMod (5^n))*W = -↑(phase n C h W) := by
    rw [he,slope,mul_assoc,ZMod.inv_mul_of_unit _ (unit_nat n hw),mul_one]
  have h₁ := congrArg (ZMod.castHom (pow_dvd_pow 5 hl) (ZMod (5^l))) h₀
  simp only [map_mul,map_natCast,map_neg,reduce_phase hl C h hw] at h₁
  apply (unit_nat l hw).mul_right_cancel
  rw [h₁,slope,mul_assoc,ZMod.inv_mul_of_unit _ (unit_nat l hw),mul_one]

def partialSum (l s J C : ℕ) (x : ℝ) (P : Finset (ZMod (5^l))) :=
  (∑ h ∈ unitsIn l, ∑ W ∈ lowerWords s J,
    if slope l C h W ∈ P then liftAbs s (x + phase s C h W) else 0) / (5:ℝ)^l

def AffineBound {l : ℕ} (P : Finset (ZMod (5^l))) (j : ℕ) (B : ℝ) : Prop :=
  ∀ a : ℕ, ¬5 ∣ a → (a:ZMod (5^l)) ∈ P → ∀ c : ℤ, ∀ y : ℝ,
    (∑ v ∈ fiber j c, liftAbs j (y+↑(a*v))) ≤ B

theorem extend_part {l s j C : ℕ} (hl : 1 ≤ l) (hs : l ≤ s) (hj : j ≤ l) (hc : ¬5 ∣ C)
    (J : ℕ) (x : ℝ) {P : Finset (ZMod (5^l))} {B : ℝ} (hb : AffineBound P j B) :
    partialSum l (s+j) J C x P ≤ B * partialSum l s J C x P := by
  obtain ⟨U,hU⟩ := lower_split (by omega : 0 < s) j J
  rw [partialSum,partialSum,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun h hh => ?_
  rw [hU,mul_sum]
  refine sum_le_sum fun W hw => ?_
  simp only [slope_prefix hs]
  by_cases hp : slope l C h W ∈ P
  · simp only [if_pos hp]
    have hw' := (mem_filter.mp hw).2
    refine extend_prefix (by omega) (by omega) hc (mem_filter.mp hh).2 hw' _ ?_ x
    intro a ha he y
    exact hb a ha (by rw [reduce_slope (by omega : l ≤ s+j) hw' he]; exact hp) _ _
  · simp [hp]

theorem sum_parts {l : ℕ} {S : Finset (Finset (ZMod (5^l)))}
    (hs : ∀ a, ∃ P ∈ S, a ∈ P) (J : ℕ) (C : Units5 (places l)) (x : ℝ) :
    primitive l J C x ≤ ∑ P ∈ S, partialSum l (places l) J C.val.val x P := by
  simp only [partialSum]
  rw [← sum_div,primitive,sum_comm (s := S)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun h _ => ?_
  rw [sum_comm (s := S)]
  refine sum_le_sum fun W _ => ?_
  obtain ⟨P,hP,hp⟩ := hs (slope l C.val.val h W)
  refine le_trans ?_ (single_le_sum (f := fun Q => if slope l C.val.val h W ∈ Q then
    liftAbs (places l) (x + phase (places l) C.val.val h W) else 0)
    (fun Q _ => by split; exact lift_nonneg ..; exact le_rfl) hP)
  rw [if_pos hp,phase,ZMod.natCast_zmod_val]
  exact le_rfl

end
end CountingV3
