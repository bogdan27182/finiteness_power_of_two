import EvenPowerDigits.GridBounds

/-! Extend the numerical grid test to real arguments by a centered difference.
At a minimum on a grid cell, reflect the closer endpoint through the minimum.
The reflected point is still in the cell. -/

namespace EvenPowerDigits.Grid

open Real Finset

private theorem cos_change (t : ℝ) (ht : |t| ≤ 1) : |cos t - 1| ≤ t^2 := by
  have hh := (abs_le.mp (cos_bound ht)).1
  have hl : t^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [show |t|^4 = (t^2)^2 by rw [← sq_abs t, ← pow_mul]] at hh
  rw [abs_le]
  constructor <;> nlinarith [cos_le_one t, sq_nonneg t]

theorem cos_difference (x h : ℝ) (hh : |h| ≤ 1/8000) {k : ℕ} (hk : k ≤ 40) :
    |cos (2*π*k*(x+h-89/400)) + cos (2*π*k*(x-h-89/400)) -
      2*cos (2*π*k*(x-89/400))| ≤ 128*(k:ℝ)^2*h^2 := by
  let t := 2*π*k*h
  let y := 2*π*k*(x-89/400)
  have hk' : (k:ℝ) ≤ 40 := by exact_mod_cast hk
  have hsmall : |t| ≤ 1 := by
    unfold t
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π*k)]
    calc
      _ ≤ 2 * 4 * 40 * ((1:ℝ) / 8000) := by gcongr; exact pi_le_four
      _ ≤ _ := by norm_num
  have ht : t^2 ≤ 64*(k:ℝ)^2*h^2 := by
    unfold t
    rw [mul_pow, mul_pow]
    gcongr
    nlinarith [pi_le_four, pi_pos]
  rw [show 2*π*k*(x+h-89/400) = y+t by unfold y t; ring,
    show 2*π*k*(x-h-89/400) = y-t by unfold y t; ring, cos_add, cos_sub]
  change |cos y*cos t - sin y*sin t + (cos y*cos t + sin y*sin t) - 2*cos y| ≤ _
  rw [show cos y*cos t - sin y*sin t + (cos y*cos t + sin y*sin t) - 2*cos y =
      2*cos y*(cos t-1) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by norm_num : (0:ℝ)≤2))
    ((cos_change t hsmall).trans ht) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem second_difference (x h : ℝ) (hh : |h| ≤ 1/8000) :
    digitPolynomial (x+h) + digitPolynomial (x-h) - 2 * digitPolynomial x ≤ 18000*h^2 := by
  let g := fun (y : ℝ) (i : Fin 8) =>
    (coefficient i:ℝ) * cos (2*π*frequency i*(y-89/400))
  have hm : (∑ i : Fin 8, |(coefficient i:ℝ)| * (frequency i:ℝ)^2) = 133721 := by
    norm_num [Fin.sum_univ_succ, coefficient, frequency]
  have hs : (∑ i : Fin 8, (g (x+h) i + g (x-h) i - 2*g x i)) ≤
      ∑ i : Fin 8, |(coefficient i:ℝ)| * (frequency i:ℝ)^2 * (128*h^2) := by
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [← mul_add, mul_left_comm (2:ℝ), ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (cos_difference x h hh (frequency_bounds i).2.1)
      (abs_nonneg _)).trans_eq (by ring)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hm] at hs
  unfold g at hs
  unfold digitPolynomial
  linarith [sq_nonneg h]


theorem poly_continuous : Continuous digitPolynomial := by
  unfold digitPolynomial
  fun_prop

theorem poly_fract (x : ℝ) : digitPolynomial (Int.fract x) = digitPolynomial x := by
  unfold digitPolynomial
  congr 2
  apply sum_congr rfl
  intro i _
  congr 1
  symm
  have he : 2*π*frequency i*(x-89/400) =
      2*π*frequency i*(Int.fract x-89/400) + ↑((frequency i:ℤ)*⌊x⌋)*(2*π) := by
    push_cast
    rw [Int.fract]
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

theorem cell_lower {a b L x : ℝ} (hlen : b-a ≤ 1/4000) (hx : x ∈ Set.Icc a b)
    (ha : L ≤ digitPolynomial a) (hb : L ≤ digitPolynomial b) :
    L - 0.0004 ≤ digitPolynomial x := by
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ poly_continuous.continuousOn
  refine le_trans ?_ (hmin hx)
  obtain ⟨ha', hb'⟩ := hy
  rcases le_total (y-a) (b-y) with hl | hr
  · have hh : |y-a| ≤ 1/8000 := by rw [abs_le]; constructor <;> linarith
    have hs := second_difference y (y-a) hh
    rw [sub_sub_cancel] at hs
    have hm : digitPolynomial y ≤ digitPolynomial (y+(y-a)) :=
      hmin (show y+(y-a) ∈ Set.Icc a b from ⟨by linarith, by linarith⟩)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    linarith
  · have hh : |b-y| ≤ 1/8000 := by rw [abs_le]; constructor <;> linarith
    have hs := second_difference y (b-y) hh
    rw [add_sub_cancel] at hs
    have hm : digitPolynomial y ≤ digitPolynomial (y-(b-y)) :=
      hmin (show y-(b-y) ∈ Set.Icc a b from ⟨by linarith, by linarith⟩)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    linarith

/-- Include both endpoints of a run of grid cells. -/
theorem run_lower {a b : ℕ} (hab : a < b) {L x : ℝ}
    (hx : (a:ℝ)/4000 ≤ x) (hy : x ≤ (b:ℝ)/4000)
    (hgrid : ∀ j : ℕ, a ≤ j → j ≤ b → L ≤ digitPolynomial (j/4000)) :
    L - 0.0004 ≤ digitPolynomial x := by
  let j := min ⌊4000*x⌋₊ (b-1)
  have hlo : a ≤ ⌊4000*x⌋₊ := Nat.le_floor (by linarith)
  have hj : a ≤ j := le_min hlo (by omega)
  have hj' : j+1 ≤ b := by unfold j; omega
  have hx' : (j:ℝ) ≤ 4000*x := by
    have ha : 0 ≤ (a:ℝ) := by positivity
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hy' : 4000*x ≤ ((j+1:ℕ):ℝ) := by
    rcases lt_or_ge ⌊4000*x⌋₊ b with h|h
    · rw [show j = ⌊4000*x⌋₊ by unfold j; omega, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    · rw [show j+1 = b by unfold j; omega]
      linarith
  refine cell_lower ?_ ?_ (hgrid j hj (by omega)) (hgrid (j+1) (by omega) hj')
  · push_cast
    linarith
  · exact ⟨by linarith, by linarith⟩

end EvenPowerDigits.Grid

namespace EvenPowerDigits
open Grid

theorem digitPolynomial_lower (x : ℝ) : 0.0005 ≤ digitPolynomial x := by
  rw [← poly_fract x]
  have h := run_lower (a := 0) (b := 4000) (L := 0.0009) (x := Int.fract x) (by decide)
    (by simp) (by simpa using (Int.fract_lt_one x).le)
    (fun j _ hj => le_trans (by split <;> norm_num) (grid_lower j hj))
  linarith

theorem digitPolynomial_nonneg (x : ℝ) : 0 ≤ digitPolynomial x :=
  le_trans (by norm_num) (digitPolynomial_lower x)

theorem digitPolynomial_arc (x : ℝ) (hx : InArcs x) : 2.007 ≤ digitPolynomial x := by
  obtain ⟨a,ha,hx,hy⟩ := hx
  rw [← poly_fract x]
  have h := run_lower (a := 400*a) (b := 400*a+180) (L := 2.0074) (x := Int.fract x)
    (by omega) (by push_cast; linarith) (by push_cast; linarith)
  have hgrid (j : ℕ) (hl : 400*a ≤ j) (hu : j ≤ 400*a+180) :
      2.0074 ≤ digitPolynomial (j / 4000) := by
    have hj : onArc j = true := by
      rw [onArc, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
      constructor <;> omega
    simpa only [hj, if_true] using grid_lower j (by omega)
  linarith [h hgrid]

end EvenPowerDigits
