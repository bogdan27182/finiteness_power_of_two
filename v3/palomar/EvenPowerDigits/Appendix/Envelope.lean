module

public import EvenPowerDigits.Appendix.Interpolation
public import EvenPowerDigits.PhiBounds

@[expose] public section


namespace EvenPowerDigits.Appendix

open Real Moment

noncomputable def phi' (x : ℝ) :=
  (-4*π*sin (2*π*x) - 8*π*sin (4*π*x))/5

noncomputable def phi'' (x : ℝ) :=
  (-8*π^2*cos (2*π*x) - 32*π^2*cos (4*π*x))/5

theorem phi_deriv (x : ℝ) : HasDerivAt phi (phi' x) x := by
  have ha := ((hasDerivAt_id' x).const_mul (2*π)).cos
  have hb := ((hasDerivAt_id' x).const_mul (4*π)).cos
  convert (((hasDerivAt_const x (1:ℝ)).add (ha.const_mul 2)).add (hb.const_mul 2)).div_const 5
    using 1 <;> try rfl
  unfold phi'
  ring

theorem phi_second (x : ℝ) : HasDerivAt phi' (phi'' x) x := by
  have ha := ((hasDerivAt_id' x).const_mul (2*π)).sin
  have hb := ((hasDerivAt_id' x).const_mul (4*π)).sin
  convert ((ha.const_mul (-4*π)).sub (hb.const_mul (8*π))).div_const 5 using 1 <;> try rfl
  unfold phi''
  ring

theorem phi_bound (x : ℝ) : |phi'' x| < 80 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_cos_le_one (2*π*x))
  obtain ⟨hl',hu'⟩ := abs_le.mp (abs_cos_le_one (4*π*x))
  unfold phi''
  rw [abs_lt]
  have h := sq_nonneg π
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl h, mul_le_mul_of_nonneg_left hu h,
    mul_le_mul_of_nonneg_left hl' h, mul_le_mul_of_nonneg_left hu' h,pi_sq]

theorem phi_interval {L a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b)
    (ha : |phi a| ≤ L) (hb : |phi b| ≤ L) : |phi t| ≤ L + 10*(b-a)^2 := by
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := barycentric hab ht
  have h := interpolate hab.le hu hv hs
    (show ContinuousOn phi _ by unfold phi; fun_prop)
    (fun x _ => phi_deriv x) (fun x _ => phi_second x) (by norm_num)
    (fun x _ => (phi_bound x).le)
  have he := add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
  rw [← add_mul, hs,one_mul] at he
  have hg := abs_add_le (u*phi a) (v*phi b)
  rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] at hg
  linarith only [he,hg,h,abs_sub_abs_le_abs_sub (phi (u*a+v*b)) (u*phi a+v*phi b)]

theorem ceilDiv_eq (a b : ℕ) (hb : 0 < b) : ceilDiv a b = ⌈(a:ℝ)/b⌉₊ := by
  apply eq_of_forall_ge_iff
  intro n
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [Nat.ceil_le,div_le_iff₀ hp,← Nat.cast_mul,Nat.cast_le,ceilDiv,← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

variable {m : ℕ}

theorem point_eq (hg : 10*m ∣ 4000) (x : ℕ) :
    ((x*(4000/(10*m)):ℕ):ℝ)/4000 = (x:ℝ)/(10*m:ℕ) := by
  have h := Nat.mul_div_cancel' hg
  have he : (((10*m:ℕ):ℝ))*↑(4000/(10*m):ℕ) = 4000 := by exact_mod_cast h
  have hp : 0 < 10*m := Nat.pos_of_dvd_of_pos hg (by decide)
  rw [Nat.cast_mul,div_eq_div_iff (by norm_num) (by positivity)]
  linear_combination x*he

theorem A_error (hg : 10*m ∣ 4000) (x : ℕ) :
    |(A m x:ℝ) - 5*S*phi ((x:ℝ)/(10*m:ℕ))| < 8 := by
  let j := x*(4000/(10*m))
  have ha := abs_lt.mp (C_error j)
  have hb := abs_lt.mp (C_error (2*j))
  have h := point_eq hg x
  change (j:ℝ)/4000 = _ at h
  rw [← h,phi,show 4*π*(j/4000) = 2*π*(↑(2*j:ℕ):ℝ)/4000 by push_cast; ring,
    show 2*π*(j/4000) = 2*π*j/4000 by ring]
  change |((↑S + 2*C j + 2*C (2*j):ℤ):ℝ) - _| < 8
  rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,abs_lt]
  constructor <;> linarith

theorem ceiling_bound (hg : 10*m ∣ 4000) (x H : ℕ) (hH : (A m x).natAbs ≤ H) :
    |phi ((x:ℝ)/(10*m:ℕ))| ≤ (ceilDiv (H+8) 5:ℝ) / S := by
  have hs : (0:ℝ) < S := by norm_num [S]
  have ha : |(A m x:ℝ)| ≤ H := by
    have hh := Int.ofNat_le.mpr hH
    rw [Int.natCast_natAbs] at hh
    exact_mod_cast hh
  have hb := abs_lt.mp (A_error hg x)
  rw [ceilDiv_eq _ _ (by decide),le_div_iff₀ hs]
  apply le_trans _ (Nat.le_ceil _)
  push_cast at hb ⊢
  rw [← abs_of_pos hs, ← abs_mul,abs_le]
  constructor <;> linarith [abs_le.mp ha]

noncomputable def U (m x : ℕ) := (W m x:ℝ) / S

theorem envelope (hg : 10*m ∣ 4000) (x : ℕ) (t : ℝ) (ht : cell (10*m) x t) :
    |phi t| ≤ U m x := by
  let n := 10*m
  have hn : 0 < n := Nat.pos_of_dvd_of_pos hg (by decide)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (0:ℝ) < S := by norm_num [S]
  let H := max (A m x).natAbs (A m (x+1)).natAbs
  have ha := ceiling_bound hg x H (le_max_left _ _)
  have hb := ceiling_bound hg (x+1) H (le_max_right _ _)
  have h₁ : (x:ℝ)/n < ((x+1:ℕ):ℝ)/n := by gcongr; omega
  have h₂ : t ∈ Set.Icc ((x:ℝ)/n) (((x+1:ℕ):ℝ)/n) := by
    rw [Set.mem_Icc,div_le_iff₀ hn',le_div_iff₀ hn',mul_comm t,Nat.cast_add,Nat.cast_one]
    exact ht
  have h := phi_interval h₁ h₂ ha hb
  have hc : 10*(((x+1:ℕ):ℝ)/n - (x:ℝ)/n)^2 ≤ (ceilDiv (10*S) (n^2):ℝ)/S := by
    rw [ceilDiv_eq _ _ (by positivity),le_div_iff₀ hs]
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  unfold U W
  rw [Nat.cast_min,le_div_iff₀ hs,le_min_iff]
  refine ⟨mul_le_of_le_one_left hs.le (phi_le_one _),?_⟩
  rw [Nat.cast_add,← le_div_iff₀ hs,add_div]
  exact h.trans (add_le_add le_rfl hc)

theorem weight_le (m x : ℕ) : U m x ≤ 1 := by
  rw [U,div_le_iff₀ (by norm_num [S]),one_mul,Nat.cast_le]
  exact min_le_left _ _

end EvenPowerDigits.Appendix
