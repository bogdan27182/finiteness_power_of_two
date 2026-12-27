module

public import CountingV3.BlockMajor

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
theorem cut (a i s : ℕ) (c : ℤ) (x : ℝ) :
    PairGrid.affine a (i+s) c x ≤ 15^s * PairGrid.affine a i c x := by
  obtain ⟨U,hU⟩ := upper_residue i s c
  let f (w : ℕ) := liftAbs (i+s) (x+↑(a*w))
  have he : (∑ W ∈ fiber (i+s) c, f W) =
      ∑ v ∈ fiber i c, ∑ V ∈ fiber s (U v), f (v+10^i*V) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,fiber,sum_filter,EvenPowerDigits.words_split]
    refine sum_congr rfl fun v _ => ?_
    simp_rw [hU]
    by_cases h : (2:ℤ)^i ∣ (v:ℤ)-c <;> simp only [h,true_and,false_and,ite_true,ite_false,Complex.ofReal_sum,Complex.ofReal_zero,sum_const_zero]
  rw [PairGrid.affine]
  refine le_trans (b := ∑ v ∈ fiber i c, ∑ k ∈ range (2^i), weight i s k (x+↑(a*v)) *
      PairGrid.affine a s (U v) (branch i s k (x+↑(a*v)))) ?_ ?_
  · refine le_of_eq (he.trans (sum_congr rfl fun v _ => ?_))
    simp only [PairGrid.affine,mul_sum]
    rw [sum_comm (s := range (2^i))]
    refine sum_congr rfl fun w _ => ?_
    unfold f
    rw [show ((a*(v+10^i*w):ℕ):ℝ) = ((a*v:ℕ):ℝ)+10^i*((a*w:ℕ):ℝ) by push_cast; ring,
      ← add_assoc,CountingV3.lift_split]
  rw [PairGrid.affine,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← CountingV3.weight_sum i s,mul_comm (15^s:ℝ),sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (PairGrid.coarse ..)
    (CountingV3.weight_nonneg ..)

theorem maximal_pt {S : PairGrid.Class} {l : ℕ} (h : A.Major) (hp : A.Positive)
    (hs : A.m ∣ i) (hi : A.m ≤ i) (hl : i ≤ l)
    (a : ℕ) (ha : ¬5 ∣ a) (ht : (a:R5 l) ∈ PairGrid.slopes S l)
    (c : ℤ) (x : ℝ) :
    PairGrid.affine a i c x ≤ A.X S i 0 (a:R5 l).val := by
  have he := A.hm.trans hi
  have hg : good S (a:R5 i) := by
    rw [Slope.good,ZMod.val_natCast,Nat.dvd_mod_iff (dvd_pow_self _ (by omega : i ≠ 0)),
      show (↑(a%5^i):R5 8) = a from (ZMod.natCast_eq_natCast_iff ..).mpr
          (Nat.mod_mod_of_dvd _ (pow_dvd_pow _ he))]
    exact ⟨ha,PairGrid.member (he.trans hl) ht⟩
  have hh : (↑(a:R5 l).val:R5 i) = a := by
    rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd a (pow_dvd_pow _ hl)
  rw [hh,X,if_pos hg]
  exact A.major_affine h hp hs a c x
end Alphabet

end
end CountingV3.Weighted
