module

public import CountingV3.TwoPlaces
public import CountingV3.LiftWords

@[expose] public section


/-! Uniform cost of extending a lower word at a unit frequency. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 800000

def wordSum (s J C h : ℕ) (x : ℝ) :=
  ∑ W ∈ lowerWords s J, liftAbs s (x + phase s C h W)

theorem word_nonneg (s J C h : ℕ) (x : ℝ) : 0 ≤ wordSum s J C h x :=
  sum_nonneg fun _ _ => lift_nonneg ..

theorem extend_prefix {s j C h W : ℕ} (hs : 0 < s) (hj : j ≤ s)
    (hc : ¬5 ∣ C) (hh : ¬5 ∣ h) (hw' : ¬5 ∣ W) {B : ℝ} (c : ℤ)
    (hb : ∀ a : ℕ, ¬5 ∣ a → (a:ZMod (5^(s+j))) = slope (s+j) C h W → ∀ y : ℝ,
      (∑ v ∈ fiber j c, liftAbs j (y+↑(a*v))) ≤ B)
    (x : ℝ) :
    (∑ V ∈ fiber j c, liftAbs (s+j) (x + phase (s+j) C h (W+10^s*V))) ≤
      B * liftAbs s (x + phase s C h W) := by
  obtain ⟨a,ha,hslope,he⟩ := affine_phase hs hj hc hh hw'
  let y := x + phase (s+j) C h W
  calc
    _ = ∑ V ∈ fiber j (c), ∑ k ∈ range (2^s),
        weight s j k y * liftAbs j (branch s j k y + ↑(a*V)) := by
      refine sum_congr rfl fun V _ => ?_
      rw [lift_mod (s+j) x _ _ (he V),Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,← add_assoc,lift_split]
    _ ≤ ∑ k ∈ range (2^s), weight s j k y * B := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb a ha hslope _) (weight_nonneg ..)
    _ = _ := by
      rw [← sum_mul,weight_sum,mul_comm]
      exact congrArg (B * ·) (lift_mod s x _ _ (reduce_phase (Nat.le_add_right s j) C h hw'))

theorem extend_word {s j C h : ℕ} (hs : 0 < s) (hj : j ≤ s)
    (hc : ¬5 ∣ C) (hh : ¬5 ∣ h) {B : ℝ}
    (hb : ∀ c x a, ¬ 5 ∣ a → (∑ v ∈ fiber j c, liftAbs j (x+↑(a*v))) ≤ B)
    (J : ℕ) (x : ℝ) :
    wordSum (s+j) J C h x ≤ B * wordSum s J C h x := by
  obtain ⟨U,hU⟩ := lower_split hs j J
  rw [wordSum,hU,wordSum,mul_sum]
  refine sum_le_sum fun W hw => ?_
  exact extend_prefix hs hj hc hh (mem_filter.mp hw).2 _ (fun a ha _ y => hb _ y a ha) x

theorem affine_one (c : ℤ) (x : ℝ) (a : ℕ) (_ha : ¬ 5 ∣ a) :
    ∑ v ∈ fiber 1 c, liftAbs 1 (x+↑(a*v)) ≤ 15 := by
  have he : words 1 = range 5 := by decide +kernel
  refine le_trans (sum_le_sum (g := fun _ => (3:ℝ)) fun _ _ => lift_one _) ?_
  have hc : (fiber 1 c).card ≤ 5 :=
    (card_filter_le _ _).trans (by rw [he,card_range])
  rw [sum_const,nsmul_eq_mul]
  linarith only [show ((fiber 1 c).card:ℝ) ≤ 5 by exact_mod_cast hc]

theorem extend_many {s C h : ℕ} (hs : 2 ≤ s) (hc : ¬5 ∣ C) (hh : ¬5 ∣ h)
    (m J : ℕ) (x : ℝ) :
    wordSum (s+m) J C h x ≤ 3 * 5.85^m * wordSum s J C h x := by
  have hw := word_nonneg s J C h x
  induction m using Nat.twoStepInduction with
  | zero => simp only [add_zero,pow_zero]; linarith
  | one =>
    exact (extend_word (by omega : 0 < s) (by omega) hc hh affine_one J x).trans
      (by rw [pow_one]; linarith)
  | more m ih _ =>
    rw [← add_assoc]
    refine (extend_word (by omega : 0 < s+m) (by omega) hc hh affine_two J x).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 5.85^2)).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)

def unitsIn (l : ℕ) := (Icc 1 (5^l:ℕ)).filter (fun h => ¬ 5 ∣ h)

theorem places_floor (l : ℕ) :
    (places l:ℝ) ≤ 3.82255*l ∧ 3.82255*l < (places l:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem places_min {l : ℕ} (hl : 1 ≤ l) : 2 ≤ places l := by
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  exact_mod_cast show (2:ℝ) ≤ places l by linarith only [h,(places_floor l).2]

theorem extend_sum {B : ℝ} (hb : ∀ l : ℕ, 1 ≤ l → ∀ J C x,
      primitive l J C x ≤ B * R 3.82255 ^ l)
    {l s C : ℕ} (hl : 1 ≤ l) (hs : places l ≤ s) (hc : ¬5 ∣ C) (J : ℕ) (x : ℝ) :
    ∑ h ∈ unitsIn l, wordSum s J C h x ≤
      3 * 5.85^(s-places l) * (B * R 3.82255 ^ l * 5^l) := by
  have hp := places_min hl
  let u := (unit_nat (places l) hc).unit
  have he : (∑ h ∈ unitsIn l, wordSum (places l) J C h x) ≤ B * R 3.82255 ^ l * 5^l :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 5^l)).mp (hb l hl J u x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ 3 * 5.85^(s-places l)))
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  have h' := extend_many hp hc (mem_filter.mp hh).2 (s-places l) J x
  rwa [Nat.add_sub_of_le hs] at h'

end
end CountingV3
