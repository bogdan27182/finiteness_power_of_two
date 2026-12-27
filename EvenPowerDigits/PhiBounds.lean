module

public import EvenPowerDigits.MomentTransfer
public import EvenPowerDigits.MomentTable
public import EvenPowerDigits.Cosine

@[expose] public section


/-! A signed interpolation bound for the single-digit transform. -/

namespace EvenPowerDigits.Moment

open Real Grid

private theorem cos_shift {y h : ℝ} (hh : |h| ≤ 1) :
    |cos (y+h) + cos (y-h) - 2*cos y| ≤ 2*h^2 := by
  have hc : |cos h - 1| ≤ h^2 := by
    have hl := (abs_le.mp (cos_bound hh)).1
    have h2 : h^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [show |h|^4 = (h^2)^2 by rw [← sq_abs h, ← pow_mul]] at hl
    rw [abs_le]
    constructor <;> nlinarith [cos_le_one h,sq_nonneg h]
  rw [cos_add, cos_sub, show cos y*cos h - sin y*sin h + (cos y*cos h + sin y*sin h) -
    2*cos y = 2*cos y*(cos h-1) by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by norm_num : (0:ℝ)≤2))
    hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem phi_second (x h : ℝ) (hh : |h| ≤ 1/800) :
    |phi (x+h) + phi (x-h) - 2*phi x| ≤ 256*h^2 := by
  have bound (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 16) :
      |cos (u*(x+h)) + cos (u*(x-h)) - 2*cos (u*x)| ≤ 2*u^2*h^2 := by
    have ht : |u*h| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hu]
      nlinarith
    rw [mul_add,mul_sub,mul_assoc,← mul_pow]
    exact cos_shift ht
  have h₁ := abs_le.mp (bound (2*π) (by positivity) (by linarith [pi_bounds.2]))
  have h₂ := abs_le.mp (bound (4*π) (by positivity) (by linarith [pi_bounds.2]))
  have hp : π^2*h^2 ≤ 16*h^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [pi_bounds.2,pi_pos]) (sq_nonneg _)
  unfold phi
  rw [abs_le]
  constructor <;> linarith

theorem phi_cell {a b L δ x : ℝ} (hlen : b-a ≤ 2*δ) (hd : δ ≤ 1/800)
    (hx : x ∈ Set.Icc a b) (ha : |phi a| ≤ L) (hb : |phi b| ≤ L) :
    |phi x| ≤ L + 256*δ^2 := by
  have hc : Continuous (fun x => |phi x|) := by unfold phi; fun_prop
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  refine (hmax hx).trans ?_
  have step (h : ℝ) (hh : |h| ≤ δ) (hp : |phi (y+h)| ≤ L)
      (hm : y-h ∈ Set.Icc a b) : |phi y| ≤ L + 256*δ^2 := by
    have hv : |phi (y-h)| ≤ |phi y| := hmax hm
    have hs := abs_le.mp (phi_second y h (hh.trans hd))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    rcases le_total 0 (phi y) with hpos|hneg
    · rw [abs_of_nonneg hpos] at hv ⊢
      linarith [le_abs_self (phi (y-h)),le_abs_self (phi (y+h))]
    · rw [abs_of_nonpos hneg] at hv ⊢
      linarith [neg_le_abs (phi (y-h)),neg_le_abs (phi (y+h))]
  obtain ⟨h₁,h₂⟩ := hy
  rcases le_total (y-a) (b-y) with h|h
  · exact step (a-y) (by rw [abs_le]; constructor <;> linarith) (by rwa [add_sub_cancel])
      ⟨by linarith, by linarith⟩
  · exact step (b-y) (by rw [abs_le]; constructor <;> linarith) (by rwa [add_sub_cancel])
      ⟨by linarith, by linarith⟩

theorem phi_sample (j : ℕ) :
    |phi (j/4000) - ((raw j:ℝ) - 3*scale)/(5*scale)| ≤ 3/1000000 := by
  have h₁ := abs_le.mp (sample_error j)
  have h₂ := abs_le.mp (sample_error (2*j))
  unfold decode at h₁ h₂
  unfold phi raw
  push_cast at h₂ ⊢
  rw [show 4*π*(j/4000) = 2*π*(2*j)/4000 by ring,
      show 2*π*(j/4000) = 2*π*j/4000 by ring,
      show ((2*(sample j:ℝ)+2*sample (2*j))-3*scale)/(5*scale) =
        (2*((sample j:ℝ)/scale) + 2*((sample (2*j):ℝ)/scale) - 3)/5 by
        have := scale_pos
        field_simp]
  rw [abs_le]
  constructor <;> linarith

theorem node {j p W : ℕ} (h : endpoint j p W = true) :
    |phi (j/4000)| ≤ W / (denom:ℝ) - p / (denom:ℝ) + 3/1000000 := by
  rw [endpoint, Nat.ble_eq] at h
  have h' : (width j:ℝ)*denom + p*(5*(scale:ℝ)) ≤ W*(5*(scale:ℝ)) := by exact_mod_cast h
  have hw : |(raw j:ℝ)-3*scale| ≤ (width j:ℝ) := by
    simp only [width, Nat.cast_add]
    rw [abs_le]
    constructor <;> linarith [show (raw j:ℝ) ≤ ((raw j - 3*scale:ℕ):ℝ) + 3*scale by
      exact_mod_cast (show raw j ≤ raw j - 3*scale + 3*scale by omega),
      show 3*(scale:ℝ) ≤ ((3*scale - raw j:ℕ):ℝ) + raw j by
        exact_mod_cast (show 3*scale ≤ 3*scale - raw j + raw j by omega),
      Nat.cast_nonneg (α := ℝ) (raw j - 3*scale), Nat.cast_nonneg (α := ℝ) (3*scale - raw j)]
  have hs := scale_pos
  have h5s : 0 < 5*(scale:ℝ) := mul_pos (by norm_num) hs
  have hd : (0:ℝ) < denom := by norm_num [denom]
  have hb : |((raw j:ℝ) - 3*scale)/(5*scale)| ≤ W / (denom:ℝ) - p / (denom:ℝ) := by
    rw [abs_div,abs_of_pos h5s]
    refine (div_le_div_of_nonneg_right hw h5s.le).trans ?_
    field_simp
    linarith
  have ha := phi_sample j
  linarith [abs_sub_abs_le_abs_sub (phi (j/4000)) (((raw j:ℝ)-3*scale)/(5*scale))]

theorem envelope {W : ℕ → ℕ} {m step p n : ℕ}
    (hgrid : 10*m*step = 4000) (hstep : step ≤ 10)
    (hpad : 3/1000000 + 256*((step:ℝ)/8000)^2 ≤ p / (denom:ℝ))
    (hsize : 10*m ≤ 2^n) (hc : Certificate.allRows (checkW W m step p) n 0 = true)
    (i : ℕ) (hi : i < 10*m) (t : ℝ) (ht : cell (10*m) i t) :
    |phi t| ≤ (W i:ℝ) / denom := by
  have hh := Certificate.allRows_spec hc i (by simp) (by simpa using hi.trans_le hsize)
  rw [checkW, if_pos hi, Bool.and_eq_true] at hh
  have h₀ := node hh.1
  have h₁ := node hh.2
  have hl : (step:ℝ) ≤ 10 := by exact_mod_cast hstep
  have he : ((10*m:ℕ):ℝ)*step = 4000 := by exact_mod_cast hgrid
  have hs : (0:ℝ) ≤ step := Nat.cast_nonneg _
  have hx : t ∈ Set.Icc (((i*step:ℕ):ℝ)/4000) ((((i+1)*step:ℕ):ℝ)/4000) := by
    have ha := mul_le_mul_of_nonneg_right ht.1 hs
    have hb := mul_le_mul_of_nonneg_right ht.2 hs
    rw [mul_right_comm _ t,he] at ha hb
    rw [Set.mem_Icc,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have h := phi_cell (δ := (step:ℝ)/8000) (by push_cast; linarith)
    (by linarith) hx h₀ h₁
  linarith only [h,hpad]

end EvenPowerDigits.Moment
