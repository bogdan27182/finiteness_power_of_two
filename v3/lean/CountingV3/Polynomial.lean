import CountingV3.Alphabet

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

def poly (s : ℕ) (g : ℕ → ℂ) (x : ℝ) :=
  ∑ v ∈ range (A.count s), g v * e ((A.valAt s v:ℝ)*x)
def polyW (s : ℕ) := A.poly s fun v => (A.W s v:ℂ)
def polyC (s : ℕ) := A.poly s (A.C s)

theorem poly_split (hi : A.m ∣ i) (j : ℕ) (f g h : ℕ → ℂ)
    (he : ∀ v < A.count i, ∀ w, h (v+A.count i*w) = f v*g w) (x : ℝ) :
    A.poly (i+j) h x = A.poly i f x * A.poly j g (10^i*x) := by
  have hp : 0 < A.count i := pow_pos A.hs _
  rw [poly,A.count_split hi,split_range _ _ hp,poly,poly,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [he v (mem_range.mp hv),A.value hi j v w (mem_range.mp hv)]
  push_cast
  rw [add_mul,mul_right_comm (10^i:ℝ),mul_comm _ (A.valAt j w:ℝ),e_add]
  ring

theorem polyW_split (hi : A.m ∣ i) (j : ℕ) (x : ℝ) :
    A.polyW (i+j) x = A.polyW i x * A.polyW j (10^i*x) :=
  A.poly_split hi j _ _ _ (fun v hv w => by rw [A.W_split hi j v w hv,Complex.ofReal_mul]) x

theorem polyC_split (hi : A.m ∣ i) (j : ℕ) (x : ℝ) :
    A.polyC (i+j) x = A.polyC i x * A.polyC j (10^i*x) :=
  A.poly_split hi j _ _ _ (fun v hv w => A.C_split hi j v w hv) x

theorem per (s : ℕ) (f : ℕ → ℂ) (x : ℝ) (k : ℤ) :
    A.poly s f (x+k) = A.poly s f x := by
  refine sum_congr rfl fun w _ => ?_
  rw [mul_add,e_add,← Int.cast_mul,e_int,mul_one]

def costW (s : ℕ) (f : ℕ → ℂ) :=
  ∑ v ∈ range (A.count s), ‖f v‖ * (6.4*|(A.valAt s v:ℝ)|)

theorem cost_nn (s : ℕ) (f : ℕ → ℂ) : 0 ≤ A.costW s f := by unfold costW; positivity

theorem lip (s : ℕ) (f : ℕ → ℂ) (x y : ℝ) :
    ‖A.poly s f x - A.poly s f y‖ ≤ A.costW s f * |x-y| := by
  rw [poly,poly,← sum_sub_distrib,costW,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Disc.e_lip _ _ _) (norm_nonneg _)

def Major :=
  ∃ M : ℕ, 0 < M ∧ ∀ t : ℕ, t ≤ M →
    ‖digitProduct A.m (t/M)‖ + (Slope.cost A.m + A.costW A.m (A.C A.m))*(1/M)
      ≤ ‖A.polyC A.m (t/M)‖

theorem major_one (h : A.Major) (x : ℝ) :
    ‖digitProduct A.m x‖ ≤ ‖A.polyC A.m x‖ := by
  obtain ⟨M,hM,h⟩ := h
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
  have hh : ‖digitProduct A.m y‖ - ‖digitProduct A.m (i/M)‖ ≤ Slope.cost A.m * (1/M) :=
    (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans
      ((product_lip _ _ _).trans (mul_le_mul_of_nonneg_left he (cost_nonneg _))))
  have hg : ‖A.polyC A.m (i/M)‖ - ‖A.polyC A.m y‖ ≤ A.costW A.m (A.C A.m)*(1/M) := by
    rw [abs_sub_comm] at he
    exact (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans
      ((A.lip _ _ _ _).trans (mul_le_mul_of_nonneg_left he (A.cost_nn ..))))
  have hx : y+⌊x⌋ = x := by unfold y Int.fract; ring
  have hf : A.polyC A.m (y+⌊x⌋) = A.polyC A.m y := A.per ..
  rw [hx] at hf
  have ht := product_period A.m y ⌊x⌋
  rw [hx] at ht
  rw [ht,hf]
  linarith only [hh,hg,h i hi]

theorem major (h : A.Major) (hs : A.m ∣ s) (x : ℝ) :
    ‖digitProduct s x‖ ≤ ‖A.polyC s x‖ := by
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing x with
  | zero =>
    have hw : EvenPowerDigits.words 0 = {0} := by decide +kernel
    simp [digitProduct,hw,polyC,poly,count,C,muls,valAt,ix]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm (A.m*n),product_split,A.polyC_split dvd_rfl,norm_mul,norm_mul]
    exact mul_le_mul (A.major_one h x) (ih _) (norm_nonneg _) (norm_nonneg _)

def lift (s : ℕ) (x : ℝ) :=
  (∑ v ∈ range (2^s), ‖A.polyW s ((x+5^s*v)/10^s)‖) / 2^s

theorem lift_nn (s : ℕ) (x : ℝ) : 0 ≤ A.lift s x := by unfold lift; positivity

def bWeight (i j k : ℕ) (x : ℝ) := ‖A.polyW i (branch i j k x)‖ / (2:ℝ)^i

end Alphabet

end
end CountingV3.Weighted
