module

public import CountingV3.Extension

@[expose] public section


/-! Frequencies of exact five-adic valuation v. The v-digit lifts have the
same branch weights for every unit frequency and every lower word. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 800000

theorem strip_coefficient {s C : ℕ} (hs : 0 < s) (hc : ¬ 5 ∣ C) (v : ℕ) :
    ∃ D : ℕ, ¬ 5 ∣ D ∧ (2:ZMod (5^s))^v * D = C := by
  have ht := unit_nat s (by decide : ¬ 5 ∣ 2)
  push_cast at ht
  have ht' := ht.pow v
  let d := ((2:ZMod (5^s))^v)⁻¹ * C
  have hd : IsUnit d :=
    (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ ht')).mul (unit_nat s hc)
  refine ⟨d.val,val_unit hs hd,?_⟩
  rw [ZMod.natCast_zmod_val]
  unfold d
  rw [← mul_assoc,ZMod.mul_inv_of_unit _ ht',one_mul]

theorem scale_mod {s a b : ℕ} (h : (a:ZMod (5^s)) = b) (v : ℕ) :
    (↑(5^v*a):ZMod (5^(s+v))) = ↑(5^v*b) := by
  rw [ZMod.natCast_eq_natCast_iff] at h ⊢
  unfold Nat.ModEq at *
  rw [pow_add,mul_comm (5^s),Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]

theorem strip_phase {s v C D W : ℕ} (hs : 0 < s) (hw : ¬ 5 ∣ W)
    (hd : (2:ZMod (5^s))^v * D = C) (h V : ℕ) :
    (phase (s+v) C (5^v*h) (W+10^s*V) : ZMod (5^(s+v))) =
      ↑(10^v*phase s D h W) := by
  have h₀ : (10:ZMod (5^s))^s = 0 := by
    rw [← Nat.cast_ofNat (n := 10),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _
  have he : (↑(C*h):ZMod (5^s)) = ↑(2^v*phase s D h W*(W+10^s*V)) := by
    push_cast
    rw [h₀,zero_mul,add_zero,mul_assoc,phase_eq _ _ _ hw,← mul_assoc,hd]
  have h' := scale_mod he v
  have hV : 5 ∣ 10^s*V := dvd_mul_of_dvd_left (dvd_pow (by decide : 5 ∣ 10) hs.ne') _
  have hw' : ¬ 5 ∣ W+10^s*V := by omega
  apply (unit_nat (s+v) hw').mul_right_cancel
  rw [phase_eq _ _ _ hw']
  push_cast at h' ⊢
  rw [show (10:ZMod (5^(s+v))) = 5*2 by norm_num,mul_pow]
  linear_combination h'

theorem strip_word {A : ℝ} (ha : ∀ i c, ((fiber i c).card:ℝ) ≤ A * 2.500001^i)
    {s v C D : ℕ} (hs : 0 < s) (hd : (2:ZMod (5^s))^v * D = C) (J h : ℕ) :
    wordSum (s+v) J C (5^v*h) 0 ≤
      A * 2.500001^v * ∑ k ∈ range (2^v),
        weight v s k 0 * wordSum s J D h (branch v s k 0) := by
  obtain ⟨U,hU⟩ := lower_split hs v J
  rw [wordSum,hU]
  simp only [wordSum,mul_sum]
  rw [sum_comm (s := range (2^v))]
  refine sum_le_sum fun W hw => ?_
  rw [← mul_sum]
  let q := phase s D h W
  let z := ∑ k ∈ range (2^v), weight v s k 0 * liftAbs s (branch v s k 0 + q)
  have hz : 0 ≤ z := sum_nonneg fun k _ => mul_nonneg (weight_nonneg ..) (lift_nonneg ..)
  calc
    _ = ∑ _V ∈ fiber v (U W), z := by
      refine sum_congr rfl fun V _ => ?_
      rw [lift_mod (s+v) 0 _ _ (strip_phase hs (mem_filter.mp hw).2 hd h V),
        Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_comm s v]
      exact lift_split v s 0 q
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ha _ _) hz

theorem strip_sum {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ i c, ((fiber i c).card:ℝ) ≤ A * 2.500001^i)
    (hb : ∀ l : ℕ, 1 ≤ l → ∀ J C x, primitive l J C x ≤ B * R 3.82255 ^ l)
    {l s C : ℕ} (hl : 1 ≤ l) (hs : places l ≤ s) (hc : ¬5 ∣ C) (J v : ℕ) :
    ∑ h ∈ unitsIn l, wordSum (s+v) J C (5^v*h) 0 ≤
      A * 2.500001^v * (3^v * (3 * 5.85^(s-places l) * (B * R 3.82255 ^ l * 5^l))) := by
  have hs' : 0 < s := lt_of_lt_of_le (by have := places_min hl; omega) hs
  obtain ⟨D,hD,hd⟩ := strip_coefficient hs' hc v
  refine (sum_le_sum (s := unitsIn l) fun h _ => strip_word ha hs' hd J h).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := posR 3.82255
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lift_max v 0) (by positivity))
  rw [← weight_sum v s,sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (extend_sum hb hl hs hD J _) (weight_nonneg ..)

/-- Group a nonnegative sum by exact valuation. -/
theorem by_valuation (n : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ h ∈ Ico 1 (5^n), g h ≤
      ∑ v ∈ range n, ∑ h ∈ unitsIn (n-v), g (5^v*h) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not (s := Ico 1 (5^(n+1))) (fun i => 5 ∣ i),
      sum_range_succ',add_comm (∑ i ∈ (Ico 1 (5^(n+1))).filter (fun i : ℕ => 5 ∣ i), g i),
      add_comm (∑ v ∈ range n, ∑ h ∈ unitsIn (n+1-(v+1)), g (5^(v+1)*h))]
    apply add_le_add
    · simp only [Nat.sub_zero,pow_zero,one_mul]
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hg i)
      intro i hi
      obtain ⟨hi,h₅⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨Ico_subset_Icc_self hi,h₅⟩
    · have he : (∑ i ∈ (Ico 1 (5^(n+1))).filter (fun i : ℕ => 5 ∣ i), g i) =
          ∑ i ∈ Ico 1 (5^n), g (5*i) := by
        symm
        refine sum_bij (fun i _ => 5*i) ?_ (fun _ _ _ _ h => by omega) ?_ (fun _ _ => rfl)
        · intro i hi
          rw [mem_Ico] at hi
          rw [mem_filter,mem_Ico,pow_succ']
          exact ⟨by omega,dvd_mul_right _ _⟩
        · intro i hi
          obtain ⟨hi,k,rfl⟩ := mem_filter.mp hi
          rw [mem_Ico,pow_succ'] at hi
          exact ⟨k,mem_Ico.mpr (by omega),rfl⟩
      rw [he]
      simpa only [Nat.add_sub_add_right,pow_succ',mul_assoc] using
        ih (fun i => g (5*i)) (fun _ => hg _)

end
end CountingV3
