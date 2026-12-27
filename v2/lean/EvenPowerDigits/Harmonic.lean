import EvenPowerDigits.Orthogonality
import EvenPowerDigits.Cosine

/-! A bound for the cost of completing the real linear phase. -/

namespace EvenPowerDigits

open Finset

private theorem sin_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    x/2 ≤ Real.sin x ∧ 1/4 ≤ Real.cos x := by
  have ha : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have h := (abs_le.mp (Real.sin_bound ha)).1
  have hc := (abs_le.mp (Real.cos_bound ha)).1
  rw [abs_of_nonneg hx] at h hc
  have h3 := pow_le_pow_of_le_one hx hu (show 1 ≤ 3 by decide)
  have h5 := pow_le_pow_of_le_one hx hu (show 1 ≤ 5 by decide)
  have h2 := pow_le_pow_of_le_one hx hu (show 0 ≤ 2 by decide)
  have h4 := pow_le_pow_of_le_one hx hu (show 0 ≤ 4 by decide)
  constructor <;> linarith

theorem chord_lower {x : ℝ} (hx : |x| ≤ 1/2) : |x|/2 ≤ ‖e x - 1‖ := by
  let y := Real.pi * |x| / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hu : y ≤ 1 := by
    unfold y
    nlinarith [Grid.pi_bounds.2, abs_nonneg x]
  have hl : |x| ≤ y := by
    unfold y
    nlinarith [Grid.pi_bounds.1, abs_nonneg x]
  obtain ⟨hs,hc⟩ := sin_lower hy hu
  have he : |x| / 2 ≤ 2 * Real.sin (Real.pi * |x|) := by
    rw [show Real.pi * |x| = 2*y by unfold y; ring, Real.sin_two_mul]
    nlinarith [mul_le_mul hs hc (by norm_num) (by linarith)]
  unfold e
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, show 2 * Real.pi * x / 2 = Real.pi*x by ring]
  refine he.trans ?_
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_abs_self _
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg, mul_neg]
    exact neg_le_abs _

/-- Each coefficient at distance d ≥ 1 from the nearest frequency is
bounded by 8N/d, before dividing by N. -/
theorem off_center_partial (T : ℕ) {N : ℕ} (d : ℕ) {x : ℝ}
    (hN : 0 < N) (hd : (d:ℝ)+1 ≤ 2 * |x|) (hx : 2 * |x| ≤ N) :
    ‖dirichlet T (x / N)‖ ≤ 8 * N * (1 / ((d:ℝ)+1)) := by
  have hn : (0:ℝ) < N := by positivity
  have h : |x / (N:ℝ)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    linarith
  have hh := chord_lower h
  rw [abs_div, abs_of_pos hn] at hh
  have hc : ((d:ℝ)+1)/(4*N) ≤ ‖e (x/N) - 1‖ := by
    apply le_trans _ hh
    field_simp
    linarith
  have hle := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (dirichlet_geom T _)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hle
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

theorem off_center {N : ℕ} (d : ℕ) {x : ℝ}
    (hN : 0 < N) (hd : (d:ℝ)+1 ≤ 2 * |x|) (hx : 2 * |x| ≤ N) :
    ‖dirichlet N (x / N)‖ ≤ 8 * N * (1 / ((d:ℝ)+1)) :=
  off_center_partial N d hN hd hx

noncomputable def harmonicSum (N : ℕ) : ℝ := ∑ d ∈ range N, 1 / ((d:ℝ)+1)

theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : harmonicSum a ≤ harmonicSum b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem harmonic_five (w : ℕ) : harmonicSum (5^w) ≤ 1 + 4*(w:ℝ) := by
  induction w with
  | zero => norm_num [harmonicSum]
  | succ w ih =>
    rw [pow_succ, show 5^w * 5 = 5^w + 5^w * 4 by omega, Nat.cast_succ]
    unfold harmonicSum at *
    rw [sum_range_add]
    have h : ∑ d ∈ range (5^w*4), 1 / (((5^w+d:ℕ):ℝ)+1) ≤ 4 := by
      refine (sum_le_sum (g := fun _ => 1 / (5:ℝ)^w) ?_).trans ?_
      · intro d _
        push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg (α := ℝ) d)])
      · rw [sum_const,card_range,nsmul_eq_mul]
        push_cast
        field_simp
        norm_num
    linarith


/-- The order of the characters may depend on β. Centering the interval
at round(Nβ) gives two harmonic tails of the same length. -/
theorem dirichlet_mass_partial (w : ℕ) (β : ℝ) (hw : 1 ≤ w) {T : ℕ} (hT : T ≤ 5^w) :
    ∃ b : ℤ, ∑ j ∈ range (5^w), ‖dirichlet T (β - ((b+j : ℤ) : ℝ) / 5^w)‖ ≤
      (5:ℝ)^w * (81*w) := by
  let N := 5^w
  obtain ⟨n,hn⟩ := (show Odd N from (by decide : Odd (5:ℕ)).pow)
  have hn' : 0 < N := by unfold N; positivity
  let a := round ((N:ℝ)*β)
  let b := a - n
  let D := fun j : ℕ => ‖dirichlet T (β - ((b+j : ℤ) : ℝ) / N)‖
  have ha : |(N:ℝ)*β-a| ≤ 1/2 := abs_sub_round _
  have hr : (N:ℝ) = 2*n+1 := by exact_mod_cast hn
  have h (j : ℕ) : D j = ‖dirichlet T (((N:ℝ)*β-a + ((n:ℝ)-j)) / N)‖ := by
    unfold D b
    congr 2
    push_cast
    field_simp
    ring
  have hl : ∑ j ∈ range n, D j ≤ 8*N*harmonicSum n := by
    rw [← sum_range_reflect, harmonicSum, mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' := mem_range.mp hd
    have hd'' : (d:ℝ)+1 ≤ n := by exact_mod_cast hd'
    rw [h, show (n:ℝ)-((n-1-d:ℕ):ℝ) = d+1 by
      rw [sub_eq_iff_eq_add]; exact_mod_cast (show n = d+1+(n-1-d) by omega)]
    apply off_center_partial T d hn'
    · linarith [(abs_le.mp ha).1, le_abs_self ((N:ℝ)*β-a+(d+1)), Nat.cast_nonneg (α := ℝ) d]
    · have h' := (abs_add_le ((N:ℝ)*β-a) (d+1))
      rw [abs_of_pos (by positivity : 0 < (d:ℝ)+1)] at h'
      linarith
  have hu : ∑ d ∈ range n, D (n+1+d) ≤ 8*N*harmonicSum n := by
    rw [harmonicSum, mul_sum]
    apply sum_le_sum
    intro d hd
    have hd' : (d:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hd
    rw [h, show (n:ℝ)-((n+1+d:ℕ):ℝ) = -(d+1) by push_cast; ring]
    apply off_center_partial T d hn'
    · linarith [(abs_le.mp ha).2, neg_le_abs ((N:ℝ)*β-a+ -(d+1)), Nat.cast_nonneg (α := ℝ) d]
    · have h' := abs_add_le ((N:ℝ)*β-a) (-(d+1))
      rw [abs_neg,abs_of_pos (by positivity : 0 < (d:ℝ)+1)] at h'
      linarith
  have hc : D n ≤ (N:ℝ) := (dirichlet_le T _).trans (by exact_mod_cast hT)
  have hs : ∑ j ∈ range N, D j ≤ (N:ℝ) * (81*w) := by
    conv => lhs; rw [show N = n+1+n by omega, sum_range_add, sum_range_succ]
    have hh : harmonicSum n ≤ 5*w := (harmonic_mono (show n ≤ 5^w by change n ≤ N; omega)).trans
      ((harmonic_five w).trans (by have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
                                   linarith))
    have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)
    have hm' := mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) N)
    linarith
  exact ⟨b,by simpa only [D,N,Nat.cast_pow,Nat.cast_ofNat] using hs⟩

theorem dirichlet_mass (w : ℕ) (β : ℝ) (hw : 1 ≤ w) :
    ∃ b : ℤ, ∑ j ∈ range (5^w), ‖dirichlet (5^w) (β - ((b+j : ℤ) : ℝ) / 5^w)‖ ≤
      (5:ℝ)^w * (81*w) :=
  dirichlet_mass_partial w β hw le_rfl

end EvenPowerDigits
