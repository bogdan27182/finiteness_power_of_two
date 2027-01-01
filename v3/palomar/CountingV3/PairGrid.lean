module

public import CountingV3.Correlations
public import CountingV3.DiscCertificate

@[expose] public section


/-! Two ordinary places at a time. On a cell of the shift grid the
next two-place branch stays in a single cell, so both comparison
values are affine. Bound the centered digit polynomial times the
comparison value by its endpoint values and a curvature allowance. -/
namespace CountingV3.PairGrid
noncomputable section
open Real Finset EvenPowerDigits Disc
open scoped Classical
set_option maxHeartbeats 1300000

def product (x : ℝ) := ∑ w ∈ words 2, e (((w:ℝ)-22)*x)
def variation := ∑ w ∈ words 2, 6.4*|(w:ℝ)-22|
def curvature := ∑ w ∈ words 2, ((w:ℝ)-22)^2

theorem product_eq (x : ℝ) : ‖product x‖ = ‖digitProduct 2 x‖ := by
  have he : product x = digitProduct 2 x * e (-22*x) := by
    rw [product,digitProduct,sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [← e_add,show ((w:ℝ)-22)*x = x*w + -22*x by ring]
  rw [he,norm_mul,norm_e,mul_one]

theorem lip (a b : ℝ) :
    |‖digitProduct 2 a‖-‖digitProduct 2 b‖| ≤ variation * |a-b| := by
  rw [← product_eq,← product_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [product,product,← sum_sub_distrib,variation,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w _ => e_lip _ _ _)

theorem chord (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖digitProduct 2 (mix t a b)‖ ≤ mix t ‖digitProduct 2 a‖ ‖digitProduct 2 b‖ +
      curvature * (5*(b-a)^2) := by
  simp only [← product_eq]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add (norm_blend ht _ _) ?_)
  rw [norm_sub_rev]
  simpa only [product,curvature,norm_one,one_mul,mix] using
    chord_sum (words 2) (fun _ => 1) (fun w => (w:ℝ)-22) a b ht

def error (a b u v : ℝ) :=
  curvature * (5*(b-a)^2) * max u v + variation * |a-b| * |u-v| / 4

theorem compare (a b : ℝ) {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖digitProduct 2 (mix t a b)‖ * mix t u v ≤
      mix t (‖digitProduct 2 a‖ * u) (‖digitProduct 2 b‖ * v) + error a b u v := by
  have he := mixed_error ht (lip a b) (le_refl |u-v|)
  have ht' := sub_nonneg.mpr ht.2
  have hm : 0 ≤ mix t u v := add_nonneg (mul_nonneg ht' hu) (mul_nonneg ht.1 hv)
  have hc : mix t u v ≤ max u v := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (le_max_left u v) ht',
      mul_le_mul_of_nonneg_left (le_max_right u v) ht.1]
  have h₀ : 0 ≤ curvature := sum_nonneg fun _ _ => sq_nonneg _
  unfold error
  linarith only [mul_le_mul_of_nonneg_right (chord a b ht) hm, he,
    mul_le_mul_of_nonneg_left hc (show 0 ≤ curvature * (5*(b-a)^2) by positivity)]

variable {r q N : ℕ}
abbrev Table (r q N : ℕ) := ZMod (2^r) → ZMod (N*5^q) → ℝ

def eval (V : Table r q N) (c : ZMod (2^r)) (i : ZMod (N*5^q)) (t : ℝ) :=
  mix t (V c i) (V c (i+1))

theorem eval_bounds {V : Table r q N} {H : ℝ} (h : ∀ c i, 1 ≤ V c i ∧ V c i ≤ H)
    (c i) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 1 ≤ eval V c i t ∧ eval V c i t ≤ H := by
  have hn := sub_nonneg.mpr ht.2
  unfold eval mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (h c i).1 hn, mul_le_mul_of_nonneg_left (h c (i+1)).1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left (h c i).2 hn, mul_le_mul_of_nonneg_left (h c (i+1)).2 ht.1]

def point (N z : ℕ) (t : ℝ) := ((z:ℝ)+t)/(100*N)
def frac (z : ℕ) (t : ℝ) := (((z%100:ℕ):ℝ)+t)/100
def next (V : Table r q N) (c : ZMod (2^r)) (z : ℕ) (t : ℝ) :=
  eval V c ↑(z/100) (frac z t)

theorem frac_mem (z : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    frac z t ∈ Set.Icc (0:ℝ) 1 := by
  have hm : ((z%100:ℕ):ℝ) ≤ 99 := by exact_mod_cast (show z%100 ≤ 99 by omega)
  unfold frac
  constructor <;> linarith only [ht.1,ht.2,hm,Nat.cast_nonneg (α := ℝ) (z%100)]

def entry (V : Table r q N) (c : ZMod (2^r)) (z : ℕ) (t : ℝ) :=
  ‖digitProduct 2 (point N z t)‖ * next V c z t
def upper (V : Table r q N) (c : ZMod (2^r)) (z : ℕ) (t : ℝ) :=
  entry V c z t + error (point N z 0) (point N z 1) (next V c z 0) (next V c z 1)

theorem cell {V : Table r q N} {H : ℝ} (h : ∀ c i, 1 ≤ V c i ∧ V c i ≤ H)
    (c z) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    entry V c z t ≤ mix t (upper V c z 0) (upper V c z 1) := by
  have hp (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ next V c z s :=
    zero_le_one.trans (eval_bounds h _ _ (frac_mem z hs)).1
  have he := compare (point N z 0) (point N z 1)
    (hp 0 ⟨le_rfl,zero_le_one⟩) (hp 1 ⟨zero_le_one,le_rfl⟩) ht
  rw [show mix t (point N z 0) (point N z 1) = point N z t by unfold mix point; ring,
    show mix t (next V c z 0) (next V c z 1) = next V c z t by unfold next eval mix frac; ring] at he
  unfold upper entry mix
  unfold mix at he
  linarith only [he]

theorem reduce [NeZero N] (V : Table r q N) (c : ZMod (2^r)) (z : ℕ) (t : ℝ) :
    entry V c z t = entry V c (z%(100*(N*5^q))) t := by
  have hp : point N z t = point N (z%(100*(N*5^q))) t +
      ↑((5^q*(z/(100*(N*5^q))) : ℕ):ℤ) := by
    have hh : (((z%(100*(N*5^q))):ℕ):ℝ)+100*(N*5^q)*↑(z/(100*(N*5^q)):ℕ) = z := by
      exact_mod_cast Nat.mod_add_div z (100*(N*5^q))
    unfold point
    rw [Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hN := NeZero.pos N
    field_simp
    linarith only [hh]
  unfold entry next frac
  rw [hp,product_period,Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mod_mul_right_div_self,
    show ((↑(z/100%(N*5^q)):ZMod (N*5^q))) = ↑(z/100) from
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod _ _)]

end
end CountingV3.PairGrid
