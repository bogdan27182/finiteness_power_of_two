module

public import CountingV3.HighLinear

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n s w k j i r h : ℕ}

theorem first_branch (a : R5 s) (u : R5 r) (p v : ℕ) :
    join a u * (↑(p+10^s*v:ℕ):R5 (s+r)) = (a.val:R5 (s+r))*(p:R5 (s+r)) +
      10^s * fArg a.val p (10^s) v u.val := by
  unfold Slope.join fArg
  push_cast
  ring

theorem phase_increment {k : ℕ} (he : s+w = k) (p v B : R5 n) :
    (5:R5 n)^w*B*(p+10^s*v) = 5^w*B*p+5^k*(2^s*B)*v := by
  rw [← he,pow_add,show (10:R5 n) = 2*5 by norm_num,mul_pow]
  ring

theorem index_branch (he : s+w = k) (hj : k+h = j) (p v B b : R5 n) :
    (2:R5 n)^j*(5^w*B*(p+10^s*v) + 5^k*b*(p+10^s*v)⁻¹) =
      2^j*(5^w*B*p) + 10^k*(2^h*mArg p (10^s) (2^s*B) v b) := by
  rw [phase_increment he,← hj,pow_add,show (10:R5 n) = 2*5 by norm_num,mul_pow,mul_pow]
  unfold mArg
  ring

theorem last_branch (he : s+w = k) (hj : k+h = j) (a p v B b y : R5 n) :
    (2:R5 n)^j*(5^w*B*(p+10^s*v) - 5^k*b*(p+10^s*v)⁻¹)*(a+10^s*y) =
      2^j*(5^w*B*p)*a + 10^k*(2^h*gArg a p (10^s) (2^s*B) v b y) := by
  rw [phase_increment he,← hj,pow_add,← he,show (10:R5 n) = 2*5 by norm_num]
  unfold gArg
  simp only [mul_pow,pow_add]
  ring

theorem unit_factor {m : ℤ} (hm : m ∈ slice k w) (i n : ℕ) (hn₀ : 0 < n) {B : ℕ}
    (hb : ¬5 ∣ B) : ∃ L : R5 n, IsUnit L ∧ 2^i*(↑(-m*B):R5 n) = 5^w*L := by
  obtain ⟨_,⟨d,rfl⟩,hd⟩ := mem_filter.mp hm
  have hn : ¬5 ∣ d := by
    intro h
    apply hd
    rw [pow_succ]
    exact mul_dvd_mul dvd_rfl h
  have hu : IsUnit (d:R5 n) := unit_cast hn₀ hn
  have h₂ : IsUnit (2:R5 n) := by simpa using unit_nat n (by decide : ¬5 ∣ 2)
  refine ⟨2^i*(-(d:R5 n)*B),(h₂.pow i).mul (hu.neg.mul (unit_nat n hb)),?_⟩
  push_cast
  ring

end
end CountingV3.Projected
