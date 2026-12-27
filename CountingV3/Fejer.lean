module

public import CountingV3.Transfer

@[expose] public section


/-! A short positive trigonometric kernel. Working modulo the odd factor
of the period treats even and odd steps in one argument. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped ComplexConjugate Classical
variable {α : Type}

def peak (k N : ℕ) (x : ℤ) := ∑ i ∈ range N, chi k (x*i)

theorem peak_lower {k N j : ℕ} (hj : 6*N*j ≤ 5^k) {x : ℤ}
    (hx : x ≡ j [ZMOD 5^k]) : (N:ℝ)/2 ≤ ‖peak k N x‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [peak,Complex.re_sum]
  have h (i : ℕ) (hi : i ∈ range N) : (1:ℝ)/2 ≤ (chi k (x*i)).re := by
    rw [chi_congr (hx.mul_right i),chi,e,Complex.exp_re]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,
      mul_zero,mul_one,sub_zero,add_zero,Real.exp_zero,one_mul,← Real.cos_pi_div_three]
    push_cast
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have hh : (6:ℝ)*i*j ≤ 5^k := by
      exact_mod_cast (show 6*i*j ≤ 5^k from le_trans (by gcongr; exact (mem_range.mp hi).le) hj)
    rw [mul_div_assoc' (2*Real.pi),div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  simpa [div_eq_mul_inv] using sum_le_sum h

theorem chi_conj (k : ℕ) (x : ℤ) : conj (chi k x) = chi k (-x) := by
  rw [chi,chi,e,e,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg,neg_div,mul_neg,Complex.ofReal_neg,neg_mul]

def coeff (S : Finset α) (x : α → ℤ) (k : ℕ) (h : ℤ) :=
  ∑ r ∈ S, chi k (x r*h)

theorem coeff_neg (S : Finset α) (x : α → ℤ) (k : ℕ) (h : ℤ) :
    ‖coeff S x k (-h)‖ = ‖coeff S x k h‖ := by
  have he : coeff S x k (-h) = conj (coeff S x k h) := by
    simp only [coeff,map_sum,chi_conj,mul_neg]
  rw [he,Complex.norm_conj]

theorem expand_peak (S : Finset α) (x : α → ℤ) (k N : ℕ) :
    ((∑ r ∈ S, ‖peak k N (x r)‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ range N, ∑ j ∈ range N, coeff S x k ((i:ℤ)-j) := by
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,peak,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [coeff,chi_conj,← chi_add,sub_eq_add_neg,mul_add,mul_neg]

theorem coeff_line (S : Finset α) (x : α → ℤ) (k N i : ℕ) (hi : i ∈ range N) :
    (∑ j ∈ range N, ‖coeff S x k ((i:ℤ)-j)‖) ≤
      2 * ∑ h ∈ range N, ‖coeff S x k h‖ := by
  let d := fun j : ℕ => ((i:ℤ)-j).natAbs
  have hm (j : ℕ) (hj : j ∈ range N) : d j ∈ range N := by
    rw [mem_range] at hi hj ⊢
    unfold d
    omega
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro h _
  let U := (range N).filter (fun j => d j = h)
  have hc : U.card ≤ 2 := by
    refine le_trans (card_le_card (t := {i-h,i+h}) ?_) card_le_two
    intro j hj
    have hh := (mem_filter.mp hj).2
    rw [mem_insert,mem_singleton]
    unfold d at hh
    omega
  calc
    _ = ∑ _j ∈ U, ‖coeff S x k h‖ := by
      apply sum_congr rfl
      intro j hj
      have hh := (mem_filter.mp hj).2
      unfold d at hh
      rcases (show (i:ℤ)-j = h ∨ (i:ℤ)-j = -(h:ℤ) by omega) with he|he
      · rw [he]
      · rw [he,coeff_neg]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)

theorem peak_upper (S : Finset α) (x : α → ℤ) (k N : ℕ) :
    (∑ r ∈ S, ‖peak k N (x r)‖ ^ 2) ≤
      (N:ℝ) * (2 * ∑ h ∈ range N, ‖coeff S x k h‖) := by
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ r ∈ S, ‖peak k N (x r)‖ ^ 2 by positivity),
    ← Complex.norm_real,expand_peak]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := range N) (fun i hi =>
    (norm_sum_le _ _).trans (coeff_line S x k N i hi))

theorem localization [Nonempty α] {k N : ℕ} (hn : 0 < N) (S : Finset α) (x : α → ℤ)
    (I : Finset ℕ) (h : ∀ j ∈ I, 6*N*j ≤ 5^k ∧ ∃ r ∈ S, x r ≡ j [ZMOD 5^k]) :
    (I.card:ℝ) * N ≤ 8 * ∑ i ∈ range N, ‖coeff S x k i‖ := by
  let U := S.filter fun r => (N:ℝ)/2 ≤ ‖peak k N (x r)‖
  have hc : I.card ≤ U.card := by
    choose! f hf hg using fun j hj => (h j hj).2
    apply card_le_card_of_injOn f
    · intro j hj
      exact mem_filter.mpr ⟨hf j hj,peak_lower (h j hj).1 (hg j hj)⟩
    intro i hi j hj he
    have hl (a : ℕ) (ha : a ∈ I) : a < 5^k := by
      have := (h a ha).1
      by_cases hh : a = 0
      · rw [hh]; positivity
      exact lt_of_lt_of_le (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hh) (by omega)) this
    have hm := hg i hi
    rw [he] at hm
    have he' := hm.symm.trans (hg j hj)
    exact Nat.ModEq.eq_of_lt_of_lt (by exact_mod_cast he') (hl _ hi) (hl _ hj)
  have hh : (I.card:ℝ) * ((N:ℝ)/2)^2 ≤ (N:ℝ) * (2 * ∑ i ∈ range N, ‖coeff S x k i‖) := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (peak_upper S x k N)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show U ⊆ S from filter_subset _ _) (by intros; positivity))
    exact sum_le_sum fun r hr => pow_le_pow_left₀ (by positivity) (mem_filter.mp hr).2 _
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < N by positivity)).mp
  linarith only [hh]

end
end CountingV3
