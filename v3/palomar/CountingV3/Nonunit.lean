module

public import CountingV3.Noise

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Restriction to a multiple of bounded valuation. The contribution
of discarded modes is controlled even when the multiplier is a nonunit. -/
variable {s k m : ℕ}

theorem bounded_mean {w : ℤ} (hm : m ≤ s) (hw : ¬(5:ℤ)^m ∣ w)
    (g : R5 s → ℝ) (hg : ∀ i, 0 ≤ g i) :
    av (fun u : R5 s => g (u*w)) ≤ 5^m * av g := by
  let t := (2:R5 s)^s
  have ht : IsUnit t := (unit_nat s (by decide : ¬ 5 ∣ 2)).pow s
  let ξ := ht.unit.inv * (w:R5 s)
  have he : 2^s*ξ = w := by
    change t * (ht.unit.inv * (w:R5 s)) = _
    rw [← mul_assoc,show t * ht.unit.inv = 1 from ht.unit.val_inv,one_mul]
  have hξ : ¬ 5^m ∣ ξ.val := by
    intro h
    let r := ZMod.castHom (pow_dvd_pow 5 hm) (R5 m)
    have h₀ : r ξ = 0 := by
      conv => lhs; rw [← ZMod.natCast_zmod_val ξ,map_natCast]
      exact (ZMod.natCast_eq_zero_iff ..).mpr h
    have hh := congrArg r he
    rw [map_mul,h₀,mul_zero,map_intCast] at hh
    exact hw (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh.symm)
  simpa only [he,mul_comm (w:R5 s)] using limited_mean ξ hξ g hg

theorem av_swap (f : R5 k → R5 s → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av,← sum_div,div_div]
  rw [sum_comm,mul_comm]

theorem av_square (f : R5 k → ℝ) : av f ^ 2 ≤ av (fun i => f i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [av,av,div_pow,sq ((5:ℝ)^k),← div_div,div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  exact h

theorem av_P (f : R5 s → ℝ) (k : ℕ) : av (P k f) = av f := by
  unfold P
  rw [av_swap (fun a u => f (inc s u + a))]
  have hh (u : R5 k) : av (fun a => f (inc s u+a)) = av f := av_perm (Equiv.addLeft _) f
  simp_rw [hh,av_const]

theorem high_le (f : R5 s → ℝ) (k : ℕ) :
    av (fun a => (high k f a)^2) ≤ 4 * av (fun a => (f a)^2) := by
  let g := fun a => (f a)^2
  calc
    _ ≤ av (fun a => 2*g a + 2*P k g a) := by
      refine av_mono fun a => ?_
      have he : P k f a ^ 2 ≤ P k g a := av_square _
      rw [high]
      change _ ≤ 2*(f a)^2 + _
      nlinarith only [he,sq_nonneg (f a + P k f a)]
    _ = _ := by rw [av_add,av_mul,av_mul,av_P]; unfold g; ring

theorem invariant (hk : k ≤ s) (f : R5 s → ℝ) (a : R5 s) (t : R5 k) :
    P k f (inc s t+a) = P k f a := by
  simp_rw [P,← add_assoc,← inc_add hk]
  exact av_perm (Equiv.addRight t) (fun u => f (inc s u+a))

theorem high_mul (hk : k ≤ s) (f : R5 s → ℝ) (v : ℕ) (u : R5 s) :
    high k (fun x : R5 s => high k f (x*v)) u = high k (fun x : R5 s => f (x*v)) u := by
  have h₀ (t : R5 k) : high k f ((inc s t+u)*v) =
      f ((inc s t+u)*v) - P k f (u*v) := by
    rw [high,add_mul,← inc_mul hk,invariant hk]
  change high k f (u*v) - av (fun t : R5 k => high k f ((inc s t+u)*v)) = _
  simp_rw [h₀]
  have he (g : R5 k → ℝ) (c : ℝ) : av (fun t => g t-c) = av g - c := by
    simp_rw [sub_eq_add_neg,av_add,av_const]
  rw [he,high,high]
  unfold P
  ring

theorem high_bounded {w : ℤ} (hk : k ≤ s) (hm : m ≤ s) (hw : ¬(5:ℤ)^m ∣ w)
    (f : R5 s → ℝ) :
    av (fun u => (high k (fun x : R5 s => f (x*w)) u)^2) ≤
      4*5^m * av (fun a => (high k f a)^2) := by
  have he (u) : high k (fun x : R5 s => f (x*w)) u =
      high k (fun x : R5 s => high k f (x*w)) u := by
    simpa using (high_mul hk f (w:R5 s).val u).symm
  simp_rw [he]
  rw [mul_assoc]
  exact (high_le _ _).trans (mul_le_mul_of_nonneg_left (bounded_mean hm hw _ (fun _ => sq_nonneg _))
    (by norm_num))

end
end CountingV3.Slope
