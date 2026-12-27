module

public import CountingV3.LawHigh

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape
variable {s w j t m : ℕ}

def divide (s w j : ℕ) (d : R5 (w+s)) : R5 s := 2^(j-w)*(↑(d.val/5^w):R5 s)

theorem divide_eq (hj : w ≤ j) {d : R5 (w+s)} (hd : d ∈ residues (w+s) w) :
    (2:R5 (w+s))^j*d = 10^w*(↑(divide s w j d).val:R5 (w+s)) := by
  let z : R5 (w+s) := 2^(j-w)*(↑(d.val/5^w):R5 (w+s))
  have he : lo s z = divide s w j d := by
    unfold z divide
    rw [lo_cut (by omega : s ≤ w+s),map_mul,map_pow,map_ofNat,map_natCast]
  rw [← he,lo,← Weighted.Alphabet.inc_scale]
  unfold z
  have hh : (5:R5 (w+s))^w * ↑(d.val/5^w) = d := by
    rw [← Nat.cast_ofNat (R := R5 (w+s)) (n := 5),← Nat.cast_pow,← Nat.cast_mul,
      Nat.mul_div_cancel' (mem_filter.mp hd).2.1,ZMod.natCast_zmod_val]
  rw [show (10:R5 (w+s)) = 2*5 by norm_num,mul_pow,
    show (2:R5 (w+s))^w*5^w*(2^(j-w)*↑(d.val/5^w)) =
      2^w*2^(j-w)*(5^w*↑(d.val/5^w)) by ring,hh,← pow_add,Nat.add_sub_of_le hj]

theorem divide_unit {d : R5 (w+s)} (hd : d ∈ residues (w+s) w) :
    IsUnit (divide s w j d) := by
  refine ((two s).pow _).mul (unit_nat s fun h => ?_)
  apply (mem_filter.mp hd).2.2
  rw [pow_succ]
  exact (Nat.dvd_div_iff_mul_dvd (mem_filter.mp hd).2.1).mp h

theorem divide_inj (hj : w ≤ j) : Set.InjOn (divide s w j) ↑(residues (w+s) w) := by
  intro d hd e he hh
  apply ((two _).pow j).mul_left_cancel
  rw [divide_eq hj hd,divide_eq hj he,hh]

def norm (P : Law) := ∑ a ∈ P.t, P.mass a

theorem norm_nn (P : Law) : 0 ≤ P.norm := sum_nonneg fun _ _ => P.nn _

theorem norm_mul (P Q : Law) (i : ℕ) : (P.times Q i).norm = P.norm * Q.norm := by
  change (∑ v ∈ P.t ×ˢ Q.t, P.mass v.1 * Q.mass v.2) = _
  rw [sum_product,norm,norm,sum_mul]
  simp_rw [mul_sum]

theorem total_le (P : Law) (c : ℤ) (z : R5 s) : P.total s c z ≤ P.norm :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => P.nn _)

theorem truncated (P Q : Law) (c : ℤ) (z : R5 t) {q : R5 (t+m)}
    (he : lo t q = z) : (P.times Q t).total (t+m) c q ≤ P.total t c z * Q.norm := by
  have hh := total_times P Q c q (0:R5 m)
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero,he] at hh
  rw [hh,total,sum_mul]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (total_le ..) (P.nn _)

theorem size (z : R5 t) : (univ.filter fun q : R5 (t+m) => lo t q = z).card ≤ 5^m := by
  have h : (∑ q : R5 (t+m), if lo t q = z then (1:ℝ) else 0) = (5:ℝ)^m := by
    rw [sum_join (i := t) (j := m)]
    have he (a : R5 t) (u : R5 m) : lo t (join a u) = a := down_join ..
    simp [he,ZMod.card]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h.le

end
end CountingV3.Projected.Law
