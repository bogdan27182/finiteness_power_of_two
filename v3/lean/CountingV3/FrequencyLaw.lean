import CountingV3.ShapeStart

namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! A finite positive measure on the integers, with labels retained.
A law may majorize a trigonometric expansion on a sampling grid. -/
structure Law where
  α : Type
  t : Finset α
  val : α → ℤ
  mass : α → ℝ
  nn : ∀ a, 0 ≤ mass a

namespace Law
open Shape
variable (P Q : Law) {i h : ℕ}

def times (i : ℕ) : Law where
  α := P.α × Q.α
  t := P.t ×ˢ Q.t
  val a := P.val a.1 + 10^i*Q.val a.2
  mass a := P.mass a.1 * Q.mass a.2
  nn _ := mul_nonneg (P.nn _) (Q.nn _)

def target (n : ℕ) (u : ℤ) (z : R5 n) :=
  (2:ℤ)^n ∣ u ∧ (u:R5 n) = z

def selected (n : ℕ) (c : ℤ) (z : R5 n) :=
  P.t.filter (fun v => target n (P.val v-c) z)

def total (n : ℕ) (c : ℤ) (z : R5 n) := ∑ v ∈ P.selected n c z, P.mass v

theorem total_nn (n : ℕ) (c : ℤ) (z : R5 n) : 0 ≤ P.total n c z :=
  sum_nonneg fun _ _ => P.nn _

theorem ten (n : ℕ) : (10:R5 n)^n = 0 := by
  rw [show (10:R5 n) = 5*2 by norm_num,mul_pow,show (5:R5 n)^n = 0 by
    exact_mod_cast ZMod.natCast_self (5^n),zero_mul]

theorem two (n : ℕ) : IsUnit (2:R5 n) := by simpa using unit_nat n (by decide : ¬5 ∣ 2)

def rep (z : R5 i) : ℤ := 2^i * (↑((((2:R5 i)^i)⁻¹*z).val):ℤ)

theorem rep_ok (z : R5 i) : target i (rep z) z := by
  refine ⟨dvd_mul_right ..,?_⟩
  simp only [rep,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,
    ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ ((two i).pow _),one_mul]

theorem target_zero (i : ℕ) (u : ℤ) : target i u 0 ↔ (10:ℤ)^i ∣ u := by
  rw [target,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,
    show (10:ℤ) = 2*5 by norm_num,mul_pow]
  exact ⟨fun h => ((show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow).mul_dvd h.1 h.2,
    fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩

theorem target_rep (u : ℤ) (z : R5 i) : target i u z ↔ (10:ℤ)^i ∣ u-rep z := by
  rw [← target_zero,target,target,Int.cast_sub,(rep_ok z).2,sub_eq_zero,
    dvd_sub_left (rep_ok z).1]

theorem target_add (u a : ℤ) (z : R5 i) (ha : target i a z) :
    target i u z ↔ (10:ℤ)^i ∣ u-a := by
  rw [← target_zero,target,target,Int.cast_sub,ha.2,sub_eq_zero,dvd_sub_left ha.1]

theorem target_shift (u : ℤ) (z : R5 (i+h)) (q : R5 h) :
    target (i+h) u (z+10^i*q.val) ↔
      (10:ℤ)^(i+h) ∣ u-(rep z + 10^i*rep q) := by
  apply target_add
  refine ⟨dvd_add (rep_ok z).1 ?_,?_⟩
  · rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by norm_num) _) (rep_ok q).1
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,(rep_ok z).2]
  congr 1
  rw [Weighted.Alphabet.inc_scale (j := h)]
  have he : lo h (rep q:R5 (i+h)) = q := by
    rw [lo_cut (by omega : h ≤ i+h),map_intCast,(rep_ok q).2]
  unfold lo at he
  rw [he]

end Law

end
end CountingV3.Projected
