import CountingV3.SplitMean

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! A sufficient finite test for any uniform shifted moment of the lift.
The length and the mesh in this criterion may depend on the order. -/
variable {s : ℕ} {p d : ℝ}

def cost (s : ℕ) := ∑ w ∈ words s, 6.4*(w:ℝ)

theorem cost_nonneg (s : ℕ) : 0 ≤ cost s := sum_nonneg fun _ _ => by positivity

theorem product_lip (s : ℕ) (x y : ℝ) :
    ‖digitProduct s x - digitProduct s y‖ ≤ cost s * |x-y| := by
  rw [digitProduct,digitProduct,← sum_sub_distrib,cost,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) w),mul_comm (w:ℝ)] using Disc.e_lip w x y

theorem lift_lip (s : ℕ) (x y : ℝ) :
    |liftAbs s x-liftAbs s y| ≤ cost s * |x-y| / 10^s := by
  rw [liftAbs,liftAbs,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^s),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ (cost s * |x-y| / 10^s) ?_).trans ?_
  · intro v _
    refine (abs_norm_sub_norm_le _ _).trans ((product_lip s _ _).trans ?_)
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by positivity : 0 < (10:ℝ)^s),
      mul_div_assoc]
  · rw [card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem grid_lip (hp : 1 ≤ p) (x y : ℝ) (s : ℕ) :
    N p (phi s x) ≤ N p (phi s y) + cost s * |x-y| / 10^s := by
  let c := cost s * |x-y| / 10^s
  have hc : 0 ≤ c := by have := cost_nonneg s; unfold c; positivity
  have hp' := zero_lt_one.trans_le hp
  refine (N_mono hp' (pos s x) (g := fun a => phi s y a + c) ?_).trans ?_
  · intro a
    have hh := (le_abs_self _).trans (lift_lip s (x+a.val) (y+a.val))
    rw [add_sub_add_right_eq_sub] at hh
    exact sub_le_iff_le_add'.mp hh
  exact (N_add hp (pos s y) (fun _ => hc)).trans (by rw [N_const hp' _ hc])

def Grid (p d : ℝ) :=
  ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ ∀ i ≤ M,
    N p (phi L (i/M)) + cost L * (1/M) / 10^L ≤ d^L

def Growth (p d : ℝ) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℕ, ∀ x, N p (phi s x) ≤ B*d^s

theorem fractional (s : ℕ) (x : ℝ) :
    N p (phi s x) = N p (phi s (Int.fract x)) := by
  have he (a : R5 s) : phi s x a = phi s (Int.fract x) ((⌊x⌋:R5 s)+a) := by
    have hp : Function.Periodic (liftAbs s) (5^s) :=
      fun z => by simpa using lift_add s z 1
    let u := (⌊x⌋:R5 s)
    have hu : (↑(5^s:ℕ):ℤ) ∣ (u.val:ℤ)-⌊x⌋ :=
      ((ZMod.intCast_eq_intCast_iff ⌊x⌋ (u.val:ℤ) _).mp
        (by rw [Int.cast_natCast,ZMod.natCast_zmod_val] : (⌊x⌋:R5 s) = (u.val:ℤ))).dvd
    obtain ⟨k,hk⟩ := hu
    have hh : (u.val:ℝ)-⌊x⌋ = 5^s*k := by exact_mod_cast hk
    rw [phi_add,phi,phi,← hp.sub_zsmul_eq (-k),zsmul_eq_mul,Int.cast_neg]
    congr 1
    unfold Int.fract
    change _ = _ + (u.val:ℝ) + _
    linarith
  rw [show phi s x = _ from funext he]
  exact N_perm _ (Equiv.addLeft (⌊x⌋:R5 s)) _

theorem growth (hp : 1 ≤ p) (hd : 1 ≤ d) (h : Grid p d) : Growth p d := by
  obtain ⟨L,M,hL,hM,h⟩ := h
  have h₀ (x : ℝ) : N p (phi L x) ≤ d^L := by
    let y := Int.fract x
    have hy : 0 ≤ y := Int.fract_nonneg _
    have hy' : y ≤ 1 := (Int.fract_lt_one _).le
    let i := ⌊M*y⌋₊
    have hi : i ≤ M := Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) hy')
    have he : |y-(i:ℝ)/M| ≤ 1/M := by
      have hh : (i:ℝ)/M ≤ y := (div_le_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,← add_div,
        le_div_iff₀ (by positivity),mul_comm,add_comm]
      exact (Nat.lt_floor_add_one _).le
    rw [fractional]
    exact (grid_lip hp y (i/M) L).trans ((add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (cost_nonneg _))
        (by positivity))).trans (h i hi))
  have hp' := zero_lt_one.trans_le hp
  have hd' := zero_lt_one.trans_le hd
  refine ⟨3^L,one_le_pow₀ (by norm_num),fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x
    by_cases hs : s < L
    · refine (N_mono hp' (pos s x) (g := fun _ => 3^L) (fun _ =>
        (lift_max s _).trans (pow_le_pow_right₀ (by norm_num) hs.le))).trans ?_
      rw [N_const hp' s (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hs)
    exact (submult hp (by positivity) h₀ (ih j (by omega)) x).trans
      (by rw [pow_add]; exact le_of_eq (by ring))

end
end CountingV3.Slope
