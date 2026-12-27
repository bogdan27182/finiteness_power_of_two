import EvenPowerDigits.Spectrum.Coefficients

namespace EvenPowerDigits.Spectrum

open Finset

theorem off_center {N : ℕ} (d : ℕ) {x : ℝ} (hN : 0 < N)
    (hd : (d:ℝ)+1 ≤ 2*|x|) (hx : 2*|x| ≤ N) :
    bound N (x / N) ≤ 1 / ((d:ℝ)+1) := by
  have hn : (0:ℝ) < N := by positivity
  have h : |x / (N:ℝ)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    linarith
  rw [bound,near_small h,abs_div,abs_of_pos hn,if_neg
    (by exact ne_of_gt (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) hn))]
  refine (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [mul_assoc,mul_div_cancel₀ _ hn.ne']
  exact hd

theorem centered_mass (w : ℕ) (β : ℝ) :
    ∃ b : ℤ, ∑ j ∈ range (5^w), bound (5^w) (β - ((b+j : ℤ) : ℝ) / (5^w:ℕ)) ≤
      3 + 8*(w:ℝ) := by
  let N := 5^w
  obtain ⟨n,hn⟩ := (show Odd N from (by decide : Odd (5:ℕ)).pow)
  have hn' : 0 < N := by unfold N; positivity
  let a := round ((N:ℝ)*β)
  let b := a - n
  let D := fun j : ℕ => bound N (β - ((b+j : ℤ) : ℝ) / N)
  have ha : |(N:ℝ)*β-a| ≤ 1/2 := abs_sub_round _
  have hr : (N:ℝ) = 2*n+1 := by exact_mod_cast hn
  have h (j : ℕ) : D j = bound N (((N:ℝ)*β-a + ((n:ℝ)-j)) / N) := by
    unfold D b
    congr 1
    push_cast
    field_simp
    ring
  have hl : ∑ j ∈ range n, D j ≤ harmonicSum n := by
    rw [← sum_range_reflect, harmonicSum]
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    have hd'' : (d:ℝ)+1 ≤ n := by exact_mod_cast hd'
    rw [h, show (n:ℝ)-((n-1-d:ℕ):ℝ) = d+1 by
      rw [sub_eq_iff_eq_add]; exact_mod_cast (show n = d+1+(n-1-d) by omega)]
    apply off_center d hn'
    · linarith [(abs_le.mp ha).1, le_abs_self ((N:ℝ)*β-a+(d+1)), Nat.cast_nonneg (α := ℝ) d]
    · have h' := (abs_add_le ((N:ℝ)*β-a) (d+1))
      rw [abs_of_pos (by positivity : 0 < (d:ℝ)+1)] at h'
      linarith
  have hu : ∑ d ∈ range n, D (n+1+d) ≤ harmonicSum n := by
    rw [harmonicSum]
    apply sum_le_sum
    intro d hd
    have hd' : (d:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hd
    rw [h, show (n:ℝ)-((n+1+d:ℕ):ℝ) = -(d+1) by push_cast; ring]
    apply off_center d hn'
    · linarith [(abs_le.mp ha).2, neg_le_abs ((N:ℝ)*β-a+ -(d+1)), Nat.cast_nonneg (α := ℝ) d]
    · have h' := abs_add_le ((N:ℝ)*β-a) (-(d+1))
      rw [abs_neg,abs_of_pos (by positivity : 0 < (d:ℝ)+1)] at h'
      linarith
  have hc : D n ≤ 1 := bound_le_one _ _
  have hs : ∑ j ∈ range N, D j ≤ 3+8*(w:ℝ) := by
    conv => lhs; rw [show N = n+1+n by omega, sum_range_add, sum_range_succ]
    have hh := (harmonic_mono (show n ≤ 5^w by change n ≤ N; omega)).trans (harmonic_five w)
    linarith
  exact ⟨b,hs⟩

theorem per_sum {Q : ℕ} (hQ : 0 < Q) (β : ℝ) (b : ℤ) :
    ∑ j ∈ range Q, bound Q (β-((b+j:ℤ):ℝ)/Q) =
    ∑ j ∈ range Q, bound Q (β-j/Q) := by
  let f (z : ℤ) := bound Q (β-z/Q)
  let F (z : ℤ) := ∑ j ∈ range Q, f (z+j)
  have he (z : ℤ) : f (z+Q) = f z := by
    have hh : (Q:ℝ) ≠ 0 := by positivity
    rw [show f (z+Q) = bound Q (β-z/Q-(1:ℤ)) by
      unfold f; push_cast; rw [add_div,div_self hh,← sub_sub]]
    unfold bound
    rw [near_sub]
    rfl
  have hs (z : ℤ) : F (z+1) = F z := by
    have h := sum_range_succ' (fun j => f (z+j)) Q
    rw [sum_range_succ,he] at h
    simp only [Nat.cast_zero,add_zero] at h
    refine Eq.symm ((add_right_cancel h).trans ?_)
    exact sum_congr rfl fun j _ => congrArg f (by push_cast; ring)
  have ht : F b = F 0 := by
    induction b using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (hs _).trans ih
    | pred i ih => exact (by simpa using (hs (-(i:ℤ)-1)).symm.trans (by simpa using ih))
  simpa only [F,f,zero_add,Int.cast_natCast] using ht

theorem bound_mass (w : ℕ) (β : ℝ) :
    ∑ j ∈ range (5^w), bound (5^w) (β-j/(5^w:ℕ)) ≤ 3+8*(w:ℝ) := by
  obtain ⟨b,hb⟩ := centered_mass w β
  rwa [per_sum (by positivity)] at hb

theorem coefficient_mass {T w : ℕ} (hT : T ≤ 5^w) (s : ℤ) (β : ℝ) :
    ∑ a ∈ range (5^w), ‖coefficient (5^w) T s a β‖ ≤ 3+8*(w:ℝ) := by
  exact le_trans (sum_le_sum (fun a _ => coefficient_bound hT (by positivity) s a β))
    (by simpa using bound_mass w β)

end EvenPowerDigits.Spectrum
