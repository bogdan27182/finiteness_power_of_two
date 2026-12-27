module

public import CountingV3.QuadraticBranch

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j s : ℕ}

theorem scale_char (i j : ℕ) (n : ℤ) :
    char5 ((10:R5 (i+j))^i*(n:R5 (i+j))) = char5 ((2:R5 j)^i*(n:R5 j)) := by
  rw [← Int.cast_ofNat (n := 10),← Int.cast_pow,← Int.cast_mul,char_cast,
    ← Int.cast_ofNat (n := 2),← Int.cast_pow,← Int.cast_mul,char_cast,chi,chi]
  congr 1
  push_cast
  rw [pow_add,show (10:ℝ)=2*5 by norm_num,mul_pow]
  field_simp

def phaseD (i j : ℕ) (β : ℤ) (p : ℕ) : R5 j := 2^i*(β:R5 j)*p

theorem phase_split (h : j ≤ i) (a : R5 i) (u : R5 j) (p v : ℕ) (β : ℤ) :
    char5 (join a u * (↑(p+10^i*v:ℕ):R5 (i+j)) ^ 2 * (β:R5 (i+j))) =
      char5 ((a.val:R5 (i+j)) * (p:R5 (i+j))^2 * (β:R5 (i+j))) *
        char5 (phaseD i j β p * ((p:R5 j)*u+2*(a.val:R5 j)*(v:R5 j))) := by
  have hz : (10:R5 (i+j))^i * 10^i = 0 := by
    rw [← pow_add,← Nat.cast_ofNat (n := 10),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow _ (show i+j ≤ i+i by omega)).trans
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _)
  let n : ℤ := β*p*((p:ℤ)*u.val+2*(a.val:ℤ)*v)
  have he : join a u * (↑(p+10^i*v:ℕ):R5 (i+j)) ^ 2 * (β:R5 (i+j)) =
      (a.val:R5 (i+j)) * (p:R5 (i+j))^2 * (β:R5 (i+j)) + 10^i*(n:R5 (i+j)) := by
    unfold Slope.join n
    push_cast
    linear_combination ((β:R5 (i+j))*(v:R5 (i+j))*((a.val:R5 (i+j))*v+2*(p:R5 (i+j))*u.val+
      10^i*(u.val:R5 (i+j))*v))*hz
  rw [he,char_add,scale_char]
  congr 2
  unfold n phaseD
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

def term (s : ℕ) (β : ℤ) (x : ℝ) (W : ℕ) (a : R5 s) :=
  char5 (a * (W:R5 s)^2 * (β:R5 s)) * phi s x (a*W)

theorem term_split (h : j ≤ i) (a : R5 i) (u : R5 j) (p v : ℕ) (β : ℤ) (x : ℝ) :
    term (i+j) β x (p+10^i*v) (join a u) =
      char5 ((a.val:R5 (i+j)) * (p:R5 (i+j))^2 * (β:R5 (i+j))) *
      ∑ n ∈ range (2^i), (weight i j n (x+↑(a.val*p)):ℂ) *
        wave a.val p (phaseD i j β p) v (branch i j n (x+↑(a.val*p))) u := by
  rw [term,phase_split h,phi_mul h,Complex.ofReal_sum,mul_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.ofReal_mul,wave,mul_left_comm]

end
end CountingV3.Projected
