import CountingV3.RawMoments

/-! Section 6. The affine block and its three correlations.
All sums in this file use counting measure. -/
namespace CountingV3.Correlations
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1300000

variable {α : Type*} [Fintype α]

def cube (f : α → ℝ) := ∑ x, f x ^ 3

theorem cube_nonneg {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ cube f :=
  sum_nonneg fun i _ => pow_nonneg (hf i) _

theorem pair (f g h : α → ℝ) (hh : ∀ i, 0 ≤ h i) :
    (∑ i, f i * g i * h i)^2 ≤ (∑ i, f i ^ 2 * h i) * (∑ i, g i ^ 2 * h i) := by
  have H := sum_mul_sq_le_sq_mul_sq univ (fun i => f i * √(h i)) (fun i => g i * √(h i))
  simp_rw [mul_pow,fun i => Real.sq_sqrt (hh i),
    show ∀ i, f i * √(h i) * (g i * √(h i)) = f i * g i * h i from
      fun i => by rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (hh i)]] at H
  exact H

theorem mixed (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, f i ^ 2 * g i)^3 ≤ (cube f)^2 * cube g := by
  let a := ∑ i, f i ^ 2 * g i
  let b := ∑ i, g i ^ 2 * f i
  have ha : 0 ≤ a := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hg i)
  have he (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i, f i^2 * g i)^2 ≤ cube f * (∑ i, g i^2 * f i) := by
    simpa only [cube,show ∀ x y : ℝ, x*y*x = x^2*y from fun x y => by ring,
      show ∀ x : ℝ, x^2*x = x^3 from fun x => by ring] using pair f g f hf
  have hc : 0 ≤ cube g := cube_nonneg hg
  rcases ha.eq_or_lt with h|h
  · change a^3 ≤ _
    rw [← h]
    simpa using mul_nonneg (sq_nonneg (cube f)) hc
  apply le_of_mul_le_mul_right _ h
  change a^3*a ≤ _
  calc
    _ = (a^2)^2 := by ring
    _ ≤ (cube f*b)^2 := pow_le_pow_left₀ (sq_nonneg _) (he f g hf) _
    _ = (cube f)^2*b^2 := mul_pow ..
    _ ≤ (cube f)^2 * (cube g*a) := mul_le_mul_of_nonneg_left (he g f hg) (sq_nonneg _)
    _ = _ := by ring

theorem holder (f g p q : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, f i * g i * (√(p i)*√(q i)))^6 ≤ cube f ^ 2 * cube g ^ 2 * cube p * cube q := by
  let h := fun i => √(p i) * √(q i)
  have hh (i) : 0 ≤ h i := by unfold h; positivity
  have h₀ : cube h ^ 2 ≤ cube p * cube q := by
    have H := sum_mul_sq_le_sq_mul_sq univ (fun i => √(p i)^3) (fun i => √(q i)^3)
    have he (x : ℝ) (hx : 0 ≤ x) : (√x^3)^2 = x^3 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hx]
    simpa only [cube,h,mul_pow,fun i => he _ (hp i),fun i => he _ (hq i)] using H
  calc
    _ = ((∑ i, f i * g i * h i)^2)^3 := by rw [← pow_mul]
    _ ≤ ((∑ i, f i ^ 2 * h i) * (∑ i, g i ^ 2 * h i))^3 :=
      pow_le_pow_left₀ (sq_nonneg _) (pair f g h hh) _
    _ ≤ (cube f ^ 2 * cube h) * (cube g ^ 2 * cube h) := by
      rw [mul_pow]
      exact mul_le_mul (mixed f h hf hh) (mixed g h hg hh)
        (pow_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hh i)) _)
        (mul_nonneg (sq_nonneg _) (cube_nonneg hh))
    _ = cube f ^ 2 * cube g ^ 2 * cube h ^ 2 := by ring
    _ ≤ _ := by rw [mul_assoc _ (cube p)]; exact mul_le_mul_of_nonneg_left h₀ (by positivity)

variable [CommRing α]

def corr (f : α → ℝ) (d : α) := ∑ x, f x * f (x+d)
def energy (f : α → ℝ) := corr fun x => f x ^ 2

theorem corr_nonneg {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) (d) : 0 ≤ corr f d :=
  sum_nonneg fun i _ => mul_nonneg (hf i) (hf _)

theorem shift (u : αˣ) (z : α) (f : α → ℝ) :
    ∑ y, f (z+u.val*y) = ∑ y, f y :=
  ((Units.mulLeft u).trans (Equiv.addLeft z)).sum_comp f

theorem square_sum (P : α → ℝ) (B : αˣ) (z d : α) :
    ∑ y, (P (z+B.val*y)*P (z+B.val*y+d))^2 = energy P d := by
  simp_rw [mul_pow]
  exact shift B z (fun a => P a^2 * P (a+d)^2)

theorem diagonal (f : α → ℝ) : (∑ v, f v)^2 = ∑ d, ∑ v, f v * f (v+d) := by
  rw [sq,sum_mul_sum,sum_comm (f := fun d v => f v * f (v+d))]
  refine sum_congr rfl fun v _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft v) (fun a => f v * f a)).symm


variable (D M P Q : α → ℝ) (A B C E L T : αˣ) (z J : α)

def term (b y v : α) : ℝ :=
  D v * M (z+L.val*v+T.val*b) * (P (A.val*v+B.val*y) * Q (C.val*v+J*b+E.val*y))

def total := ∑ b, ∑ y, (∑ v, term D M P Q A B C E L T z J b y v)^2

theorem inner (hD : ∀ i, 0 ≤ D i) (hM : ∀ i, 0 ≤ M i) (v d b : α) :
    (∑ y, term D M P Q A B C E L T z J b y v * term D M P Q A B C E L T z J b y (v+d)) ≤
      D v * D (v+d) * (M (z+L.val*v+T.val*b) * M (z+L.val*v+T.val*b+L.val*d)) *
        (√(energy P (A.val*d)) * √(energy Q (C.val*d))) := by
  let f y := P (A.val*v+B.val*y) * P (A.val*v+B.val*y+A.val*d)
  let g y := Q (C.val*v+J*b+E.val*y) * Q (C.val*v+J*b+E.val*y+C.val*d)
  have he := Real.sum_mul_le_sqrt_mul_sqrt univ f g
  rw [show ∑ i, f i ^ 2 = _ from square_sum P B (A.val*v) (A.val*d),
    show ∑ i, g i ^ 2 = _ from square_sum Q E (C.val*v+J*b) (C.val*d)] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg (hD _) (hD _)) (mul_nonneg (hM _) (hM _))))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  unfold term f g
  rw [show z+L.val*(v+d)+T.val*b = z+L.val*v+T.val*b+L.val*d by ring,
      show A.val*(v+d)+B.val*y = A.val*v+B.val*y+A.val*d by ring,
      show C.val*(v+d)+J*b+E.val*y = C.val*v+J*b+E.val*y+C.val*d by ring]
  ring

omit [CommRing α] in
theorem reorder (f : α → α → α → α → ℝ) :
    ∑ b, ∑ y, ∑ d, ∑ v, f b y d v = ∑ d, ∑ v, ∑ b, ∑ y, f b y d v := by
  have he (b) : ∑ y, ∑ d, ∑ v, f b y d v = ∑ d, ∑ v, ∑ y, f b y d v := by
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_comm
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bound (hD : ∀ i, 0 ≤ D i) (hM : ∀ i, 0 ≤ M i) :
    total D M P Q A B C E L T z J ≤ ∑ d, corr D d * corr M (L.val*d) *
      (√(energy P (A.val*d)) * √(energy Q (C.val*d))) := by
  unfold total
  simp_rw [diagonal]
  rw [reorder]
  refine sum_le_sum fun d _ => ?_
  unfold corr
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← shift T (z+L.val*v) (fun x => M x * M (x+L.val*d)),mul_sum,sum_mul]
  exact sum_le_sum fun b _ => inner D M P Q A B C E L T z J hD hM v d b

theorem cube_perm (u : αˣ) (f : α → ℝ) : cube (fun x => f (u.val*x)) = cube f :=
  Equiv.sum_comp (Units.mulLeft u) (fun x => f x ^ 3)

/-- Unnormalised version of the three-correlation inequality. -/
theorem affine (hD : ∀ i, 0 ≤ D i) (hM : ∀ i, 0 ≤ M i) :
    total D M P Q A B C E L T z J ^ 6 ≤
      cube (corr D)^2 * cube (corr M)^2 * cube (energy P) * cube (energy Q) := by
  have ht : 0 ≤ total D M P Q A B C E L T z J :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine (pow_le_pow_left₀ ht (bound D M P Q A B C E L T z J hD hM) _).trans ?_
  have h := holder (corr D) (fun d => corr M (L.val*d))
    (fun d => energy P (A.val*d)) (fun d => energy Q (C.val*d))
    (corr_nonneg hD) (fun d => corr_nonneg hM _)
    (fun d => corr_nonneg (f := fun x => P x ^ 2) (fun i => sq_nonneg _) _)
    (fun d => corr_nonneg (f := fun x => Q x ^ 2) (fun i => sq_nonneg _) _)
  rw [cube_perm,cube_perm,cube_perm] at h
  exact h

theorem at_rate {r : ℕ} (hD : ∀ i, 0 ≤ D i) (hM : ∀ i, 0 ≤ M i)
    (h : cube (corr D)^2 * cube (corr M)^2 * cube (energy P) * cube (energy Q) ≤
      ((5:ℝ)^r*3.27045^(4*r))^6) :
    √(total D M P Q A B C E L T z J / 5^r) ≤ 3.27045^(2*r) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm,← pow_mul,
    show 2*r*2 = 4*r by omega]
  exact le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    ((affine D M P Q A B C E L T z J hD hM).trans h)

/-- The three bounds can have an arbitrary common multiplicative loss.
The block length is selected once, independently of all shifts and carries. -/
theorem long_block (U : ℝ) (hu : 0 ≤ U) :
    ∃ r : ℕ, 0 < r ∧ 5 ∣ r ∧
    ∀ D M P Q : Completion.R5 r → ℝ, (∀ i, 0 ≤ D i) → (∀ i, 0 ≤ M i) →
      cube (corr D) ≤ U * 20.598^r → cube (corr M) ≤ U * 33.896^r →
      cube (energy P) ≤ 5^(4*r) * U * 428.878^r →
      cube (energy Q) ≤ 5^(4*r) * U * 428.878^r →
      ∀ A B C E L T z J, √(total D M P Q A B C E L T z J / 5^r) ≤ 3.27045^(2*r) := by
  let t : ℝ := 5*20.598*33.896*428.878/3.27045^12
  have ht : t < 1 := (div_lt_one (by norm_num)).mpr mass_tests.2.2.2.2
  have ht₀ : 0 < t := by unfold t; norm_num
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀.le ht).const_mul (U^3)
  rw [mul_zero] at hlim
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  let r := 5*(N+1)
  have he : U^3 * (5*20.598*33.896*428.878)^r ≤ (3.27045^12)^r := by
    have h := (hN r (by unfold r; omega)).le
    rwa [show t = _ from rfl,div_pow,← mul_div_assoc,div_le_one (by positivity)] at h
  refine ⟨r,by unfold r; omega,dvd_mul_right ..,?_⟩
  intro D M P Q hD hM h₀ h₁ h₂ h₃ A B C E L T z J
  apply at_rate D M P Q A B C E L T z J hD hM
  have hn (f : Completion.R5 r → ℝ) : 0 ≤ cube (energy f) :=
    cube_nonneg (corr_nonneg (f := fun x => f x^2) (fun _ => sq_nonneg _))
  calc
    _ ≤ (U * 20.598^r)^2 * (U * 33.896^r)^2 *
        (5^(4*r)*U*428.878^r) * (5^(4*r)*U*428.878^r) := by
      have ha := hn P
      have hb := hn Q
      have hc := cube_nonneg (corr_nonneg hD)
      have hd := cube_nonneg (corr_nonneg hM)
      gcongr
    _ = (5:ℝ)^(6*r) * (U^3 * (5*20.598*33.896*428.878)^r)^2 := by
      simp only [mul_pow, Nat.mul_comm 4 r, Nat.mul_comm 6 r,pow_mul]; ring
    _ ≤ (5:ℝ)^(6*r) * ((3.27045^12)^r)^2 := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]; ring_nf

end
end CountingV3.Correlations
