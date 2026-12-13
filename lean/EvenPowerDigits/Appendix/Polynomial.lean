import EvenPowerDigits.Appendix.GridCheck
import EvenPowerDigits.Appendix.Interpolation
import EvenPowerDigits.Interpolation

namespace EvenPowerDigits.Appendix

open Finset Real

def onArc (j : ℕ) := j ≤ 1780 ∧ j%400 ≤ 180

theorem onArc_iff (j : ℕ) : onArc j ↔ ∃ a : ℕ, a < 5 ∧ 400*a ≤ j ∧ j ≤ 400*a+180 := by
  constructor
  · intro h
    unfold onArc at h
    exact ⟨j/400,by omega,by omega,by omega⟩
  rintro ⟨a,ha,hl,hr⟩
  unfold onArc
  omega

theorem grid_B {j : ℕ} (hj : j < 4000) :
    19826942867 ≤ B j ∧ (onArc j → 20077820817702 ≤ B j) := by
  have hh := Certificate.allRows_spec grid_checked j (by simp) (by norm_num; omega)
  simp only [grid,if_pos hj,Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1,fun h => ?_⟩
  exact of_decide_eq_true (by simpa only [if_pos (show j ≤ 1780 ∧ j%400 ≤ 180 from h)] using hh.2)

theorem exact_minima :
    IsLeast (B '' Set.Iio 4000) 19826942867 ∧
    IsLeast (B '' {j | onArc j}) 20077820817702 := by
  refine ⟨⟨⟨2695,by norm_num,attain.1⟩,?_⟩,⟨⟨135,by norm_num [onArc],attain.2⟩,?_⟩⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact (grid_B hj).1
  · rintro _ ⟨j,hj,rfl⟩
    exact (grid_B (show j < 4000 from lt_of_le_of_lt hj.1 (by decide))).2 hj

theorem expand_B (j : ℕ) : (B j:ℝ) = 1000*S +
    ∑ i : Fin 8, (coefficient i:ℝ) * (C (frequency i*(j+3110)):ℝ) := by
  simp only [B,Fin.sum_univ_succ,frequency,coefficient,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,one_mul]
  push_cast
  ring

theorem sample_error (j : ℕ) :
    |(B j:ℝ) - 1000*S*digitPolynomial (j/4000)| ≤ 2*2295 := by
  let g (i : Fin 8) := (coefficient i:ℝ) * ((C (frequency i*(j+3110)):ℝ) -
    S*cos (2*π*frequency i*((j:ℝ)/4000-89/400)))
  have he : (B j:ℝ) - 1000*S*digitPolynomial (j/4000) = ∑ i : Fin 8, g i := by
    rw [expand_B,digitPolynomial]
    simp only [g,mul_sub,sum_sub_distrib,mul_left_comm (↑(coefficient _):ℝ) (S:ℝ),← mul_sum]
    ring
  rw [he,← Grid.mass,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => by
    dsimp only [g]
    rw [abs_mul,mul_comm (2:ℝ) |(coefficient i:ℝ)|]
    exact mul_le_mul_of_nonneg_left (C_shift j _).le (abs_nonneg _)))

theorem mass_sq : (∑ i : Fin 8, |(coefficient i:ℝ)| * (frequency i:ℝ)^2) = 133721 := by
  norm_num [Fin.sum_univ_succ,coefficient,frequency]

theorem total_error : 2*(∑ i : Fin 8, |(coefficient i:ℝ)|) +
    5*S/4000^2 * (∑ i : Fin 8, |(coefficient i:ℝ)| * (frequency i:ℝ)^2) = 417882715 := by
  rw [Grid.mass,mass_sq]
  norm_num [S]

set_option maxHeartbeats 850000 in
theorem poly_linear {a b u v : ℝ} (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1) :
    |digitPolynomial (u*a+v*b) - (u*digitPolynomial a + v*digitPolynomial b)| ≤
      133721*(5*(b-a)^2)/1000 := by
  let g (x : ℝ) (i : Fin 8) := (coefficient i:ℝ) * cos (2*π*frequency i*(x-89/400))
  let f (i : Fin 8) := g (u*a+v*b) i - (u*g a i + v*g b i)
  have he : digitPolynomial (u*a+v*b) - (u*digitPolynomial a + v*digitPolynomial b) =
      (∑ i : Fin 8, f i)/1000 := by
    simp only [f,digitPolynomial,sum_sub_distrib,sum_add_distrib,← mul_sum,g]
    linarith only [hs]
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000),← mass_sq,sum_mul]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => ?_))) (by norm_num)
  dsimp only [f,g]
  rw [mul_left_comm u (coefficient i:ℝ),mul_left_comm v (coefficient i:ℝ),← mul_add,← mul_sub,abs_mul,mul_assoc |(coefficient i:ℝ)|]
  exact mul_le_mul_of_nonneg_left (cos_linear hab hu hv hs (by positivity) _) (abs_nonneg _)

theorem polynomial_cell {a b L x : ℝ} (hab : a < b) (hlen : b-a = 1/4000) (hx : x ∈ Set.Icc a b)
    (ha : L-2*2295 ≤ 1000*S*digitPolynomial a) (hb : L-2*2295 ≤ 1000*S*digitPolynomial b) :
    (L-417882715)/(1000*S) ≤ digitPolynomial x := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := barycentric hab hx
  have hh := (abs_le.mp (poly_linear hab.le hu hv hs)).1
  have h := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  rw [← add_mul, hs,one_mul] at h
  rw [hlen] at hh
  norm_num [S] at h ⊢
  linarith only [h,hh]

theorem polynomial_range {a b : ℕ} (hab : a < b) {L x : ℝ}
    (hx : (a:ℝ)/4000 ≤ x) (hy : x ≤ (b:ℝ)/4000)
    (hgrid : ∀ j : ℕ, a ≤ j → j ≤ b → L ≤ B j) :
    (L-417882715)/(1000*S) ≤ digitPolynomial x := by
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
  have bound (i : ℕ) (hl : a ≤ i) (hu : i ≤ b) :
      L-2*2295 ≤ 1000*S*digitPolynomial (i/4000) := by
    linarith only [hgrid i hl hu,(abs_le.mp (sample_error i)).2]
  refine polynomial_cell ?_ ?_ ?_ (bound j hj (by omega)) (bound (j+1) (by omega) hj')
  · push_cast; linarith
  · push_cast; ring
  · exact ⟨by linarith, by linarith⟩

theorem circle_lower (x : ℝ) : 0.0019409060152 ≤ digitPolynomial x := by
  rw [← Grid.poly_fract x]
  have h := polynomial_range (a := 0) (b := 4000) (L := 19826942867)
    (x := Int.fract x) (by decide) (by simp) (by simpa using (Int.fract_lt_one x).le)
  refine le_trans (by norm_num [S]) (h ?_)
  intro j _ hj
  rcases hj.eq_or_lt with rfl|hj
  · exact_mod_cast (show (19826942867:ℤ) ≤ B 4000 by decide +kernel)
  exact_mod_cast (grid_B hj).1

theorem arcs_lower (x : ℝ) (hx : InArcs x) : 2.0077402934987 ≤ digitPolynomial x := by
  obtain ⟨a,ha,hx,hy⟩ := hx
  rw [← Grid.poly_fract x]
  have h := polynomial_range (a := 400*a) (b := 400*a+180) (L := 20077820817702)
    (x := Int.fract x) (by omega) (by push_cast; linarith) (by push_cast; linarith)
  refine le_trans (by norm_num [S]) (h ?_)
  intro j hl hu
  exact_mod_cast (grid_B (show j < 4000 by omega)).2 ((onArc_iff _).mpr ⟨a,ha,hl,hu⟩)

end EvenPowerDigits.Appendix
