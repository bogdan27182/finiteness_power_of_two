module

public import CountingV3.BlockData

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

/-! Splitting a weighted word allows arbitrary signed indices. The extra
term in the upper argument vanishes once the lower block is long enough. -/

theorem inc_scale (r : R5 (i+j)) :
    (10:R5 (i+j))^i * r = 10^i * (↑(r.val:R5 j).val:R5 (i+j)) := by
  conv => lhs; rw [← ZMod.natCast_zmod_val r]
  exact scale_eq (ZMod.natCast_zmod_val (r.val:R5 j)).symm

theorem inc_prod (w : ℤ) (u : R5 j) :
    (10:R5 (i+j))^i * (u.val:R5 (i+j)) * w =
      10^i * (↑(u*(w:R5 j)).val:R5 (i+j)) := by
  rw [mul_assoc,inc_scale (j := j)]
  have he : (((u.val:R5 (i+j))*(w:R5 (i+j))).val:R5 j) = u*w := by
    let r := ZMod.castHom (pow_dvd_pow 5 (show j ≤ i+j by omega)) (R5 j)
    have h := congrArg r (ZMod.natCast_zmod_val ((u.val:R5 (i+j))*(w:R5 (i+j))))
    rw [map_natCast,map_mul,map_natCast,map_intCast,ZMod.natCast_zmod_val] at h
    exact h
  rw [he]

theorem phi_split (a : R5 (i+j)) (u : R5 j) (x : ℝ) :
    Slope.phi (i+j) x (a+10^i*(u.val:R5 (i+j))) =
      ∑ n ∈ range (2^i), weight i j n (x+a.val) *
        Slope.phi j (branch i j n (x+a.val)) u := by
  rw [show a+10^i*(u.val:R5 (i+j)) = ↑(a.val+10^i*u.val) by simp,phi_cast,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← add_assoc,CountingV3.lift_split]
  rfl

theorem convert_product (a : ℕ) (u : R5 j) (hu : j ≤ i ∨ u = 0) (w v : ℤ) :
    (↑a+10^i*(u.val:R5 (i+j))) * (↑(w+10^i*v):R5 (i+j)) =
      (a:R5 (i+j))*w + 10^i*↑((a:R5 j)*v+u*w).val := by
  have hz : (10:R5 (i+j))^i * 10^i * u.val = 0 := by
    rcases hu with h|rfl
    · rw [← pow_add (10:R5 (i+j)),← Nat.cast_ofNat (n := 10),← Nat.cast_pow]
      exact mul_eq_zero_of_left ((ZMod.natCast_eq_zero_iff ..).mpr
        ((pow_dvd_pow _ (show i+j ≤ i+i by omega)).trans
          (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _))) _
    simp
  have h₀ : (10:R5 (i+j))^i * a * v = 10^i * ↑((a:R5 j)*v).val := by
    rw [scale_eq (i := i) (ZMod.natCast_zmod_val (a:R5 j)).symm]
    exact inc_prod v _
  have he (p q : R5 j) :
      (10:R5 (i+j))^i * ↑(p+q).val = (10:R5 (i+j))^i * p.val + 10^i*q.val := by
    simpa only [inc,Nat.add_sub_cancel] using inc_add (show j ≤ i+j by omega) p q
  rw [he,← h₀,← inc_prod]
  push_cast
  linear_combination (v:R5 (i+j))*hz

def low (i j a : ℕ) (x : ℝ) (w : ℤ) :=
  x + ((a:R5 (i+j))*w).val

theorem low_eq (i j a : ℕ) (x : ℝ) (w : ℤ) :
    liftAbs i (low i j a x w) = Slope.phi i x ((a:R5 i)*w) := by
  unfold low Slope.phi
  apply CountingV3.lift_mod
  let r := ZMod.castHom (pow_dvd_pow 5 (show i ≤ i+j by omega)) (R5 i)
  have he := congrArg r (ZMod.natCast_zmod_val ((a:R5 (i+j))*(w:R5 (i+j))))
  rw [map_natCast,map_mul,map_natCast,map_intCast] at he
  rw [he,ZMod.natCast_zmod_val]

theorem break_word (hi : A.m ∣ i) (j : ℕ) (a : ℕ) (u : R5 j) (hu : j ≤ i ∨ u = 0)
    (x : ℝ) (v : ℕ) (hv : v < A.count i) (c : ℤ) :
    (∑ w ∈ A.words j c, A.W (i+j) (v+A.count i*w) *
      Slope.phi (i+j) x ((↑a+10^i*(u.val:R5 (i+j))) * A.valAt (i+j) (v+A.count i*w))) =
      ∑ n ∈ range (2^i), (A.W i v * weight i j n (low i j a x (A.valAt i v))) *
        A.V j c (branch i j n (low i j a x (A.valAt i v))) a (u*A.valAt i v) := by
  simp only [V,mul_sum]
  rw [sum_comm (s := range (2^i))]
  refine sum_congr rfl fun w _ => ?_
  rw [A.W_split hi j v w hv,A.value hi j v w hv,convert_product a u hu,phi_split,mul_sum]
  exact sum_congr rfl fun n _ => by unfold low; ring

end Alphabet

end
end CountingV3.Weighted
