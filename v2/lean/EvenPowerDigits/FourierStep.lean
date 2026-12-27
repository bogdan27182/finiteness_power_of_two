import EvenPowerDigits.FourierSum

/-! The two possible units digits in a numerator, the elementary
supremum estimate, and comparison with the linear sum over a fiber. -/

namespace EvenPowerDigits

open Finset

theorem H_step {j : ℕ} {a z L R : ℤ} (t : ℝ) (hz : 0 ≤ z) (hz' : z < 5)
    (hl : 10*L+z ≡ a [ZMOD 5^(j+1)]) (hr : 10*R+(z+5) ≡ a [ZMOD 5^(j+1)]) :
    H (j+1) a t =
      |phi (translate z t)| * H j L (translate z t) +
      |phi (translate (z+5) t)| * H j R (translate (z+5) t) := by
  have ha : z ≡ a [ZMOD 5] := by
    have hh := hl.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero j))
    exact (show z ≡ 10*L+z [ZMOD 5] by rw [Int.ModEq]; omega).trans hh
  have he : numerators 1 a = {z.toNat, (z+5).toNat} := by
    ext d
    simp only [numerators,mem_filter,mem_range,pow_one,mem_insert,mem_singleton]
    have h : (d:ℤ) ≡ a [ZMOD 5] ↔ (d:ℤ) ≡ z [ZMOD 5] :=
      ⟨(·.trans ha.symm), (·.trans ha)⟩
    rw [h,Int.ModEq]
    omega
  have step (b q : ℤ) (hb : 0 ≤ b) (hc : 10*q+b ≡ a [ZMOD 5^(j+1)])
      (hd : b ≡ a [ZMOD 5]) :
      G 1 b.toNat t * H j (nextResidue 1 j a b.toNat) (((b.toNat:ℝ)+t)/10^1) =
      |phi (translate b t)| * H j q (translate b t) := by
    have hn := nextResidue_spec (k := 1) (z := b.toNat) (by simpa only [pow_one,Int.toNat_of_nonneg hb] using hd) j
    rw [pow_one,Int.toNat_of_nonneg hb,add_comm 1] at hn
    rw [H_congr (child_unique (hn.trans hc.symm))]
    have he : (b.toNat:ℝ) = b := by exact_mod_cast Int.toNat_of_nonneg hb
    simp [G,translate,he]
  rw [Nat.add_comm j,H_split,he,sum_insert (by simp; omega),sum_singleton]
  exact congrArg₂ (·+·) (step z L hz hl ha)
    (step (z+5) R (by omega) hr ((show z+5 ≡ z [ZMOD 5] by simp).trans ha))

theorem first_digits (j : ℕ) (a : ℤ) :
    ∃ z L R : ℤ, 0 ≤ z ∧ z < 5 ∧
      10*L+z ≡ a [ZMOD 5^(j+1)] ∧ 10*R+(z+5) ≡ a [ZMOD 5^(j+1)] := by
  obtain ⟨L,hl⟩ := child_exists (show a ≡ a%5 [ZMOD 5] from (Int.mod_modEq _ _).symm) j
  obtain ⟨R,hr⟩ := child_exists (show a ≡ a%5+5 [ZMOD 5] by simp [Int.ModEq]) j
  exact ⟨a%5,L,R,by omega,by omega,hl,hr⟩

theorem translate_add_five (z : ℤ) (t : ℝ) :
    translate (z+5) t = translate z t + 1/2 := by unfold translate; push_cast; ring

theorem phi_pair_pos (u : ℝ) : 0 < |phi u| + |phi (u+1/2)| := by
  by_contra! h
  have h₀ := abs_eq_zero.mp (show |phi u| = 0 by linarith [abs_nonneg (phi u), abs_nonneg (phi (u+1/2))])
  have h₁ := abs_eq_zero.mp (show |phi (u+1/2)| = 0 by linarith [abs_nonneg (phi u), abs_nonneg (phi (u+1/2))])
  rw [phi_poly] at h₀ h₁
  rw [show 2*Real.pi*(u+1/2) = 2*Real.pi*u + Real.pi by ring,Real.cos_add_pi] at h₁
  have hh : Real.cos (2*Real.pi*u) = 0 := by linarith
  rw [hh] at h₀
  norm_num at h₀

theorem H_pos (j : ℕ) (a : ℤ) (t : ℝ) : 0 < H j a t := by
  induction j generalizing a t with
  | zero => simp
  | succ j ih =>
    obtain ⟨z,L,R,hz,hz',hl,hr⟩ := first_digits j a
    rw [H_step t hz hz' hl hr, translate_add_five]
    have hin := ih L (translate z t)
    have hin' := ih R (translate z t + 1/2)
    rcases lt_or_ge 0 |phi (translate z t)| with h|h
    · positivity
    · have hp : 0 < |phi (translate z t + 1/2)| := by linarith [phi_pair_pos (translate z t)]
      positivity

/-- The elementary supremum estimate does not need a numerical certificate. -/
theorem H_elementary (j : ℕ) (a : ℤ) (t : ℝ) : H j a t ≤ (6/5)^j := by
  induction j generalizing a t with
  | zero => simp
  | succ j ih =>
    obtain ⟨z,L,R,hz,hz',hl,hr⟩ := first_digits j a
    rw [H_step t hz hz' hl hr,translate_add_five,pow_succ']
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih L _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (ih R _) (abs_nonneg _))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (phi_pair _) (by positivity)

theorem linear_le_H (j : ℕ) (V a : ℤ) (t : ℝ) :
    linear j V a t ≤ (5/2)^j * H j a t := by
  induction j generalizing a t with
  | zero => simp [linear,fiber,words]
  | succ j ih =>
    obtain ⟨z,L,R,hz,hz',hl,hr⟩ := first_digits j a
    rw [H_step t hz hz' hl hr,pow_succ', mul_assoc]
    refine (linear_step V t hl hr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [mul_add, mul_left_comm _ |phi _|, mul_left_comm ((5/2:ℝ)^j) |phi _|]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih L _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (ih R _) (abs_nonneg _))

end EvenPowerDigits
