module

public import CountingV3.Positive

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
def filtered (s : ℕ) (x : ℝ) :=
  ∑ w ∈ A.words s 0, A.C s w * e ((A.valAt s w:ℝ)*x/10^s)

theorem filtered_eq (s : ℕ) (x : ℝ) :
    (2:ℂ)^s * A.filtered s x = ∑ v ∈ range (2^s), A.polyC s ((x+5^s*v)/10^s) := by
  simp only [filtered,words,sum_filter,sub_zero,polyC,poly,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  have h := orthogonal (N := 2^s) (by positivity) (A.valAt s w)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at h
  calc
    _ = A.C s w*e ((A.valAt s w:ℝ)*x/10^s) *
        dirichlet (2^s) ((A.valAt s w:ℝ) / ((2:ℝ)^s)) := by
      rw [h]; split <;> simp [mul_comm]
    _ = _ := by
      rw [dirichlet,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_assoc,← e_add]
      congr 2
      rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
      field_simp

theorem filtered_ge (h : A.Major) (hp : A.Positive) (hs : A.m ∣ s) (x : ℝ) :
    liftAbs s x ≤ (A.filtered s x).re := by
  have he := congrArg Complex.re (A.filtered_eq s x)
  rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum] at he
  rw [liftAbs,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^s),he]
  refine sum_le_sum fun v hv => ?_
  rw [A.positive hp hs,Complex.ofReal_re]
  exact A.major h hs _

theorem oscillation (a : ℕ) (c : ℤ) (z : ℤ) (hz : (2:ℤ)^s ∣ z) :
    ‖∑ v ∈ fiber s c, e ((z:ℝ)*↑(a*v)/10^s)‖ ≤ phi s 0 (a*(z:R5 s)) := by
  obtain ⟨d,rfl⟩ := hz
  have he (v : ℕ) : e ((↑((2:ℤ)^s*d):ℝ)*↑(a*v)/10^s) =
      conj (char5 (-(((a:R5 s)*(v:R5 s))*(d:R5 s)))) := by
    rw [char_conj,neg_neg,show (a:R5 s)*(v:R5 s)*(d:R5 s) = ↑((a:ℤ)*(v:ℤ)*d) by push_cast; rfl,char_cast,chi]
    congr 1
    push_cast
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
    field_simp
  simp_rw [he]
  rw [← map_sum,Complex.norm_conj,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    mul_comm (a:R5 s)]
  exact filter_H c a d

theorem major_affine (h : A.Major) (hp : A.Positive) (hs : A.m ∣ s)
    (a : ℕ) (c : ℤ) (x : ℝ) :
    PairGrid.affine a s c x ≤ A.V s 0 0 a 0 := by
  refine (sum_le_sum (s := fiber s c) fun v _ => A.filtered_ge h hp hs (x+↑(a*v))).trans ?_
  rw [← Complex.re_sum]
  refine (Complex.re_le_norm _).trans ?_
  unfold filtered
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w hw => ?_)
  have hz : (2:ℤ)^s ∣ A.valAt s w := by simpa using (mem_filter.mp hw).2
  simp_rw [mul_add,add_div,e_add,← mul_assoc,← mul_sum]
  rw [norm_mul,norm_mul,norm_e,mul_one,add_zero]
  exact mul_le_mul (A.norm_C ..) (oscillation a c _ hz) (norm_nonneg _) (A.W_nn ..)
end Alphabet

end
end CountingV3.Weighted
