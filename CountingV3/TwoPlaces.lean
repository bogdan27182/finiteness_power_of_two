module

public import CountingV3.Lift
public import CountingV3.Cells

@[expose] public section


/-! The two-place affine estimate is deliberately weaker than the long-block
bound used for slope moments. It suffices for the valuation tail. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits EvenPowerDigits.Moment
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem product_one (x : ℝ) : ‖digitProduct 1 x‖ = 5 * |phi x| := by
  have hw : words 1 = range 5 := by decide +kernel
  rw [digitProduct,hw,← digit_transform]
  simp_rw [mul_comm x]

theorem lift_one (x : ℝ) : liftAbs 1 x ≤ 3 := by
  simp only [liftAbs,pow_one,show (2:ℕ) = 1+1 by rfl,sum_range_succ,sum_range_zero,
    Nat.cast_zero,Nat.cast_one,mul_zero,add_zero,zero_add,mul_one,product_one]
  rw [show (x+5)/10 = x/10+1/2 by ring]
  linarith only [phi_pair (x/10)]

theorem lift_max (i : ℕ) (x : ℝ) : liftAbs i x ≤ 3^i := by
  induction i generalizing x with
  | zero =>
    have hw : words 0 = {0} := by decide +kernel
    simp [liftAbs,digitProduct,hw]
  | succ i ih =>
    have h := lift_split i 1 x 0
    simp only [Nat.cast_zero,mul_zero,add_zero] at h
    rw [h,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih x) (by norm_num : (0:ℝ) ≤ 3))
    rw [← weight_sum i 1,sum_mul]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (lift_one _) (weight_nonneg ..)

namespace Cells
open EvenPowerDigits.Appendix EvenPowerDigits.Certificate

theorem term_bound {i : ℕ} {x : ℝ} (hl : (i:ℝ) ≤ 20*x) (hr : 20*x ≤ i+1) :
    ‖digitProduct 2 (x/100)‖ ≤ 25*(term i:ℝ)/(Appendix.S:ℝ)^2 := by
  have ha := Appendix.envelope (m := 200) (by decide) i (x/100)
    (by unfold cell; push_cast; constructor <;> linarith)
  have hb := Appendix.envelope (m := 20) (by decide) i (10*(x/100))
    (by unfold cell; push_cast; constructor <;> linarith)
  rw [show (2:ℕ) = 1+1 by rfl,product_split,norm_mul,pow_one,product_one,product_one]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 5))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 5))
    (mul_nonneg (by norm_num) (abs_nonneg _)) (mul_nonneg (by norm_num) ((abs_nonneg _).trans ha))) ?_
  unfold U term
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem covered {i : ℕ} (hi : i < 500) {x : ℝ} (hl : (i:ℝ) ≤ 20*x) (hr : 20*x ≤ i+1) :
    liftAbs 2 x ≤ (entry i:ℝ) / 10000 := by
  have hv (v : ℕ) :
      ‖digitProduct 2 ((x+5^2*v)/10^2)‖ ≤ 25*(term (i+500*v):ℝ)/(Appendix.S:ℝ)^2 := by
    rw [show (10:ℝ)^2 = 100 by norm_num]
    apply term_bound <;> push_cast <;> linarith
  have h := sum_le_sum (s := range (2^2)) (fun v _ => hv v)
  have ht := allRows_spec covers i (by simp) (by norm_num; omega)
  rw [test,if_pos hi,decide_eq_true_eq] at ht
  have hc : (250000:ℝ) * (term i + (term (i+500):ℝ) + term (i+1000) + term (i+1500)) ≤
      4*(Appendix.S:ℝ)^2*entry i := by exact_mod_cast ht
  unfold liftAbs
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  simp only [show (2:ℕ)^2 = 4 by decide,sum_range_succ,sum_range_zero,zero_add]
  have aux (f : ℕ → ℕ) (b : ℕ)
      (hh : (250000:ℝ) * (f i + (f (i+500):ℝ) + f (i+1000) + f (i+1500)) ≤
        4*(Appendix.S:ℝ)^2*b) :
      (∑ v ∈ range (2^2), 25*(f (i+500*v):ℝ)/(Appendix.S:ℝ)^2) / 2^2 ≤ (b:ℝ) / 10000 := by
    norm_num [Appendix.S,sum_range_succ] at hh ⊢
    linarith only [hh]
  simpa only [show (2:ℕ)^2 = 4 by decide,sum_range_succ,sum_range_zero,zero_add]
    using aux term (entry i) hc

theorem row_bound {i d : ℕ} (hi : i < 500) (hd : d < 25) (hu : ¬ 5 ∣ d) (c : ℤ) :
    ∑ v ∈ fiber 2 c, entry ((i+20*(d*v))%500) ≤ 342225 := by
  have ht := allRows_spec (slopes d hd hu) i (by simp) (by norm_num; omega)
  simp only [valid,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ := ht
  rw [decide_eq_true_eq] at h0 h1 h2 h3
  simp only [row0,row1,row2,row3,mul_zero,mul_one,add_zero] at h0 h1 h2 h3
  have hc : fiber 2 c = fiber 2 (c%4) := by
    ext v
    simp only [fiber,mem_filter,show (2:ℤ)^2 = 4 by norm_num]
    have hg : (4:ℤ) ∣ c - c%4 := by
      exact ⟨c/4,by omega⟩
    constructor
    · rintro ⟨hw,h⟩
      exact ⟨hw,by simpa using dvd_add h hg⟩
    · rintro ⟨hw,h⟩
      exact ⟨hw,by simpa using dvd_sub h hg⟩
  rw [hc]
  have hm := Int.emod_nonneg c (by decide : (4:ℤ) ≠ 0)
  have hn := Int.emod_lt_of_pos c (by decide : (0:ℤ) < 4)
  generalize c % 4 = r at *
  interval_cases r
  · have h : fiber 2 0 = {0,4,12,20,24,32,40,44} := by decide +kernel
    rw [h]
    norm_num [sum_insert]
    omega
  · have h : fiber 2 1 = {1,13,21,33,41} := by decide +kernel
    rw [h]
    norm_num [sum_insert]
    omega
  · have h : fiber 2 2 = {2,10,14,22,30,34,42} := by decide +kernel
    rw [h]
    norm_num [sum_insert]
    omega
  · have h : fiber 2 3 = {3,11,23,31,43} := by decide +kernel
    rw [h]
    norm_num [sum_insert]
    omega

theorem shifted {i : ℕ} (_hi : i < 500) {x : ℝ} (hl : (i:ℝ) ≤ 20*x) (hr : 20*x ≤ i+1)
    (a : ℕ) : liftAbs 2 (x+a) ≤ (entry ((i+20*a)%500):ℝ) / 10000 := by
  let k := (i+20*a)/500
  have he : (((i+20*a)%500:ℕ):ℝ)+500*k = i+20*(a:ℝ) := by
    exact_mod_cast Nat.mod_add_div (i+20*a) 500
  have h := covered (Nat.mod_lt (i+20*a) (by decide : 0 < 500))
      (x := x+a-5^2*k) (by linarith) (by linarith)
  rwa [← lift_add 2 _ k,sub_add_cancel] at h

end Cells

theorem affine_two (c : ℤ) (x : ℝ) (a : ℕ) (ha : ¬ 5 ∣ a) :
    ∑ v ∈ fiber 2 c, liftAbs 2 (x+↑(a*v)) ≤ (5.85:ℝ)^2 := by
  let d := a%25
  have hd : d < 25 := Nat.mod_lt _ (by decide)
  have hu : ¬ 5 ∣ d := fun h => ha ((Nat.dvd_mod_iff (by decide : 5 ∣ 25)).mp h)
  let y := 25 * Int.fract (x/25)
  have hy : 0 ≤ y := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hy' : y < 25 := (mul_lt_of_lt_one_right (by norm_num) (Int.fract_lt_one _))
  let i := ⌊20*y⌋₊
  have hi : i < 500 := Nat.floor_lt (by positivity) |>.mpr (by push_cast; linarith)
  have hp : Function.Periodic (liftAbs 2) 25 := fun t => by convert lift_add 2 t 1 using 2; norm_num
  calc
    _ ≤ ∑ v ∈ fiber 2 c, (Cells.entry ((i+20*(d*v))%500):ℝ) / 10000 := by
      refine sum_le_sum fun v _ => ?_
      have he : (↑(a*v):ZMod (5^2)) = ↑(d*v) := by
        rw [Nat.cast_mul,Nat.cast_mul]
        congr 1
        exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod _ _).symm
      rw [lift_mod 2 x _ _ he,← hp.sub_zsmul_eq ⌊x/25⌋,zsmul_eq_mul,
        show x+↑(d*v)-↑⌊x/25⌋*25 = y+↑(d*v) by unfold y Int.fract; ring]
      exact Cells.shifted hi (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _).le _
    _ ≤ _ := by
      rw [← sum_div,← Nat.cast_sum]
      have h := Nat.cast_le (α := ℝ) |>.mpr (Cells.row_bound hi hd hu c)
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h]

end
end CountingV3
