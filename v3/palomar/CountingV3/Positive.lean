module

public import CountingV3.ZeroMoment

@[expose] public section

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
def PositiveGrid :=
  (∃ r : Equiv.Perm (Fin (A.count A.m)), ∀ v, A.valAt A.m (r v) = - A.valAt A.m v ∧
    A.C A.m (r v) = conj (A.C A.m v)) ∧
  ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ, t ≤ M →
    A.costW A.m (A.C A.m)*(1/M) ≤ (A.polyC A.m (t/M)).re

theorem positive_of_grid (h : A.PositiveGrid) (x : ℝ) :
    A.polyC A.m x = ↑‖A.polyC A.m x‖ := by
  obtain ⟨⟨r,hr⟩,M,hM,h⟩ := h
  have hc : conj (A.polyC A.m x) = A.polyC A.m x := by
    let F (v : ℕ) := A.C A.m v * e ((A.valAt A.m v:ℝ)*x)
    change conj (∑ v ∈ range (A.count A.m), F v) = ∑ v ∈ range (A.count A.m), F v
    rw [← Fin.sum_univ_eq_sum_range,map_sum,← Equiv.sum_comp r (fun i => F i.val)]
    refine sum_congr rfl fun v _ => ?_
    have he (z : ℝ) : conj (e z) = e (-z) := by
      rw [e,e,← Complex.exp_conj]
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
    simp only [F,(hr v).1,(hr v).2,Int.cast_neg,neg_mul,map_mul,he]
  let y := Int.fract x
  have hy : 0 ≤ y := Int.fract_nonneg _
  have hy' : y ≤ 1 := (Int.fract_lt_one _).le
  let i := ⌊M*y⌋₊
  have hi : i ≤ M := Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) hy')
  have he : |y-(i:ℝ)/M| ≤ 1/M := by
    have hh : (i:ℝ)/M ≤ y := (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact Nat.floor_le (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,← add_div,
      le_div_iff₀ (by positivity),mul_comm,add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hg : (A.polyC A.m (i/M)).re - (A.polyC A.m y).re ≤ A.costW A.m (A.C A.m)*(1/M) := by
    rw [abs_sub_comm] at he
    rw [← Complex.sub_re]
    exact (Complex.re_le_norm _).trans ((A.lip _ _ _ _).trans
      (mul_le_mul_of_nonneg_left he (A.cost_nn ..)))
  have hx : y+⌊x⌋ = x := by unfold y Int.fract; ring
  have hf : A.polyC A.m (y+⌊x⌋) = A.polyC A.m y := A.per ..
  rw [hx] at hf
  have hn : 0 ≤ (A.polyC A.m x).re := by rw [hf]; linarith only [hg,h i hi]
  have hi' := congrArg Complex.im hc
  rw [Complex.conj_im] at hi'
  have hu : A.polyC A.m x = ↑(A.polyC A.m x).re :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  conv_rhs => rw [hu,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact hu

theorem positive (h : A.Positive) (hs : A.m ∣ s) (x : ℝ) :
    A.polyC s x = ↑‖A.polyC s x‖ := by
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing x with
  | zero => simp [polyC,poly,count,C,muls,valAt,ix]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm (A.m*n),A.polyC_split dvd_rfl,norm_mul,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (h _) (ih _)

end Alphabet

end
end CountingV3.Weighted
