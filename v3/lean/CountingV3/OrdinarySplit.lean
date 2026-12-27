import CountingV3.Noise

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 250000

/-! Decompose the translated unit words on each fiber of the slope.
The lower weights have total mass exactly equal to the shorter sum. -/
variable {i j s : ℕ}

def good (S : PairGrid.Class) (a : R5 s) :=
  ¬5 ∣ a.val ∧ (a.val:R5 8) ∈ S

def Z (S : PairGrid.Class) (s J : ℕ) (x : ℝ) (a : R5 s) :=
  if good S a then ∑ w ∈ lowerWords s J, phi s x (a*w) else 0

theorem Z_nn (S : PairGrid.Class) (s J : ℕ) (x : ℝ) (a : R5 s) :
    0 ≤ Z S s J x a := by
  unfold Z
  split
  · exact sum_nonneg fun _ _ => pos ..
  · exact le_rfl

theorem good_join (hi : 8 ≤ i) (S : PairGrid.Class) (a : R5 i) (u : R5 j) :
    good S (join a u) ↔ good S a := by
  have he (r : ℕ) (hr : r ≤ i) :
      ((join a u).val:R5 r) = (a.val:R5 r) := by
    have hh := congrArg (ZMod.castHom (pow_dvd_pow 5 hr) (R5 r)) (down_join a u)
    rw [down,map_natCast] at hh
    exact hh.trans (by rw [← map_natCast (ZMod.castHom (pow_dvd_pow 5 hr) (R5 r)),ZMod.natCast_zmod_val])
  have hd : 5 ∣ (join a u).val ↔ 5 ∣ a.val := by
    have h := he 1 (by omega)
    exact (ZMod.natCast_eq_zero_iff _ _).symm.trans ((congrArg (· = 0) h).to_iff.trans (ZMod.natCast_eq_zero_iff _ _))
  rw [good,good,hd,he 8 hi]

theorem mul_join (h : j ≤ i) (a : R5 i) (u : R5 j) (w v : ℕ) :
    join a u * ↑(w+10^i*v) =
      (↑(a.val*w+10^i*(a.val*v+u.val*w)):R5 (i+j)) := by
  have hz : (10:R5 (i+j))^i * 10^i = 0 := by
    rw [← pow_add,← Nat.cast_ofNat (n := 10),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow _ (show i+j ≤ i+i by omega)).trans
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  rw [join]
  push_cast
  linear_combination (u.val:R5 (i+j))*v*hz

theorem phi_mul (h : j ≤ i) (a : R5 i) (u : R5 j) (w v : ℕ) (x : ℝ) :
    phi (i+j) x (join a u * ↑(w+10^i*v)) =
      ∑ n ∈ range (2^i), weight i j n (x+↑(a.val*w)) *
        phi j (branch i j n (x+↑(a.val*w))) ((a.val:R5 j)*v+u*w) := by
  rw [mul_join h,phi_cast,Nat.cast_add,Nat.cast_mul (10^i),Nat.cast_pow,Nat.cast_ofNat,
    ← add_assoc,lift_split]
  refine sum_congr rfl fun n _ => ?_
  rw [show (a.val:R5 j)*v+u*w = ↑(a.val*v+u.val*w) by simp,phi_cast]

/-- Every inner sum is an affine sum with a unit coefficient of u. -/
theorem branches {S : PairGrid.Class} (hi : 8 ≤ i) (h : j ≤ i) (a : R5 i)
    (J : ℕ) (x : ℝ) (ha : good S a) :
    ∃ (T : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℝ) (c : ℕ × ℕ → ℤ) (y : ℕ × ℕ → ℝ),
      (∀ w ∈ T, 0 ≤ r w ∧ ¬5 ∣ w.1) ∧ (∑ w ∈ T, r w) = Z S i J x a ∧
      ∀ u : R5 j, Z S (i+j) J x (join a u) =
        ∑ w ∈ T, r w * H (c w) (y w) (a.val:R5 j) (u*w.1) := by
  obtain ⟨U,hU⟩ := lower_split (by omega : 0 < i) j J
  refine ⟨lowerWords i J ×ˢ range (2^i), fun w => weight i j w.2 (x+↑(a.val*w.1)),
    fun w => U w.1,fun w => branch i j w.2 (x+↑(a.val*w.1)),?_,?_,?_⟩
  · exact fun w hw => ⟨weight_nonneg ..,(mem_filter.mp (mem_product.mp hw).1).2⟩
  · rw [sum_product,Z,if_pos ha]
    refine sum_congr rfl fun w _ => ?_
    dsimp only
    rw [weight_sum,show a*(w:R5 i) = ↑(a.val*w) by simp,phi_cast]
  intro u
  rw [Z,if_pos ((good_join hi S a u).mpr ha),hU,sum_product]
  refine sum_congr rfl fun w _ => ?_
  simp only [phi_mul h,H,mul_sum]
  rw [sum_comm]

theorem sup_Z {S : PairGrid.Class} {b D : ℝ} (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (s J : ℕ) (x : ℝ) (a : R5 s) : Z S s J x a ≤ D*b^s := by
  have hd := hD.1
  have hD' : 0 ≤ D := le_trans (by positivity) hd
  have hb' := zero_lt_one.trans_le hb
  rw [Z]
  split
  · rename_i ha
    have ht : (a.val:R5 s) ∈ PairGrid.slopes S s := by
      rw [ZMod.natCast_zmod_val]
      exact mem_filter.mpr ⟨mem_univ _,Or.inr ha.2⟩
    have hh := PairGrid.pointwise hD hb le_rfl ha.1 ht (-(J:ℤ)) (x+↑(a.val*J))
    rw [exp_nat_mul,exp_log hb'] at hh
    rw [lower_sum]
    apply le_trans _ hh
    refine sum_le_sum fun w _ => ?_
    split
    · rw [show a*↑(J+w) = ↑(a.val*(J+w)) by simp,phi_cast]
      exact le_of_eq (by push_cast; ring_nf)
    · exact lift_nonneg ..
  · positivity

end
end CountingV3.Slope
