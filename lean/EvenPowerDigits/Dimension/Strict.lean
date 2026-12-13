import EvenPowerDigits.Dimension.Maxima
import EvenPowerDigits.Dimension.Convolution

/-!
The moment contradiction. Split the prefix classes into small and large
classes. Small classes are negligible by the choice of the moment. Large
classes give distinct shifts and are controlled by convolution decay.
-/

namespace EvenPowerDigits.Dim

open Finset Filter Real
open scoped Topology

theorem tendsto_multiple {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => d*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hd) tendsto_id

theorem Submult.no_decay {u : ℕ → ℝ} (h : Submult u) {d : ℕ} (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (he : ∀ᶠ n : ℕ in atTop,
      u (n+d*n) ≤ 2*exp (-a*n) * u n * u (d*n)) : False := by
  let ε := (a/2) / (1+d)
  have he' : 0 < ε := by unfold ε; positivity
  have he'' : ε * (1+d) = a/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,h₀,h₁,h₂,h₃⟩ := (he.and ((h.upper he').and
    (((tendsto_multiple hd).eventually (h.upper he')).and
      (eventually_linear (show 0 < a/2 by positivity) (log 2))))).exists
  have hh : exp (h.rate * (n+d*n:ℕ)) ≤
      2 * exp (-a*n) * exp ((h.rate+ε)*n) * exp ((h.rate+ε)*(d*n:ℕ)) := by
    refine (h.lower _).trans (h₀.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (h.pos _).le
      (by positivity)
  have h₄ : (2:ℝ) = exp (log 2) := (exp_log (by norm_num : (0:ℝ) < 2)).symm
  rw [h₄,← exp_add,← exp_add,← exp_add,exp_le_exp] at hh
  push_cast at hh
  linarith only [hh,h₃,congrArg (fun x : ℝ => x*n) he'']

namespace System

variable (S : System) {q n m : ℕ}

theorem Q_nat (q n : ℕ) : S.Q (q:ℝ) n = ∑ z, S.F n z ^ q := by
  simp only [Q,Real.rpow_natCast]

theorem Q_lower (hq : 2 ≤ q) (n : ℕ) : exp (q*S.ν*n) ≤ S.Q (q:ℝ) n := by
  refine le_trans ?_ (S.M_Q (show (1:ℝ) < q by exact_mod_cast hq) n)
  rw [mul_assoc,exp_nat_mul,Real.rpow_natCast]
  exact pow_le_pow_left₀ (exp_pos _).le (S.M_sub.lower _) _

theorem small_classes (hq : 2 ≤ q) (hq' : log S.P + 1 ≤ q*(S.ν/2)) (n : ℕ) :
    (S.P:ℝ)^n * exp (S.ν/2*n)^q ≤ exp (-1*n) * S.Q (q:ℝ) n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.Q_lower hq n) (exp_pos _).le)
  rw [show (S.P:ℝ)^n = exp (n*log S.P) by rw [exp_nat_mul,exp_log S.P_pos],
    ← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg n)]

theorem separation (n : ℕ) : S.base^n ≤ S.P^(n+S.base*n) := by
  have h : S.base ≤ S.P^S.base := (Nat.lt_pow_self S.P_large).le
  exact (Nat.pow_le_pow_left h n).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.le_add_left _ _))

theorem local_dichotomy (hq : 2 ≤ q) (n : ℕ) {a : ℝ}
    (h : ∀ B : Finset (Level S.P (S.base*n)), B.Nonempty →
      2*(S.ν/(4*S.base))*(S.base*n:ℕ) ≤ log B.card →
      ∑ z, (convolution B (S.F (S.base*n)) z)^q ≤
        exp (-a*n) * B.card^q * ∑ z, S.F (S.base*n) z ^ q)
    (x : Level S.P n) :
    ∑ y : Level S.P (S.base*n), S.F (n+S.base*n) (S.target x y)^q ≤
      (exp (S.ν/2*n)^q + exp (-a*n)*S.F n x ^ q) * S.Q (q:ℝ) (S.base*n) := by
  have hqr : (1:ℝ) < q := by exact_mod_cast hq
  have hx := S.F_nonneg n x
  have h₀ := (S.Q_sub hqr).pos (S.base*n)
  rcases le_or_gt (S.F n x) (exp (S.ν/2*n)) with hl|hl
  · have hh := S.local_moment hqr n (S.base*n) x
    simp only [Real.rpow_natCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hx hl q).trans (le_add_of_nonneg_right (by positivity))) h₀.le)
  let B := (S.fiber n x).image (S.offset n (S.base*n))
  have hb : (B.card:ℝ) = S.F n x := by rw [card_image_of_injOn (S.offset_injective (S.separation n) x)]; rfl
  have hB : 0 < (B.card:ℝ) := hb.symm ▸ ((exp_pos _).trans hl)
  have hd : (0:ℝ) < S.base := by exact_mod_cast S.base_pos
  have hB' : 2*(S.ν/(4*S.base))*(S.base*n:ℕ) ≤ log B.card := by
    apply (Real.le_log_iff_exp_le hB).mpr
    rw [hb]
    push_cast
    refine le_trans (le_of_eq ?_) hl.le
    congr 1
    field_simp
    ring
  have hh := h B (card_pos.mp (by exact_mod_cast hB)) hB'
  rw [hb,← Q_nat] at hh
  simp_rw [S.F_convolution (S.separation n)]
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) h₀.le)

theorem combined (hq : 2 ≤ q) (hq' : log S.P + 1 ≤ q*(S.ν/2)) (n : ℕ)
    {a : ℝ} (ha : a ≤ 1) (h : ∀ B : Finset (Level S.P (S.base*n)), B.Nonempty →
      2*(S.ν/(4*S.base))*(S.base*n:ℕ) ≤ log B.card →
      ∑ z, (convolution B (S.F (S.base*n)) z)^q ≤
        exp (-a*n) * B.card^q * ∑ z, S.F (S.base*n) z ^ q) :
    S.Q (q:ℝ) (n+S.base*n) ≤ 2*exp (-a*n) * S.Q (q:ℝ) n * S.Q (q:ℝ) (S.base*n) := by
  rw [Q_nat,← S.sum_targets]
  refine (sum_le_sum fun x _ => S.local_dichotomy hq n h x).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul,card_univ,ZMod.card,Nat.cast_pow,
    ← mul_sum, ← Q_nat]
  have hqr : (1:ℝ) < q := by exact_mod_cast hq
  apply mul_le_mul_of_nonneg_right _ ((S.Q_sub hqr).pos _).le
  have hh := (S.small_classes hq hq' n).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Nat.cast_nonneg n)))
    ((S.Q_sub hqr).pos _).le)
  linarith only [hh]

theorem strict (hv : 0 < S.ν) (hg : 0 < S.ν + log S.P - log S.D.card) : False := by
  have hd : (0:ℝ) < S.base := by exact_mod_cast S.base_pos
  have hη : 0 < S.ν / (4*S.base) := by positivity
  obtain ⟨ε,hε,δ,hδ,he⟩ := energy_decay S.prime (show S.P = S.p^S.e from rfl) hη hg S.tree_bounds
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 (max ((log S.P+1)/(S.ν/2)) ((log S.P+δ)/ε)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  have hq' : 2 ≤ q := by exact_mod_cast (show (1:ℝ) < q from h₁)
  have hsmall := ((div_lt_iff₀ (by positivity : 0 < S.ν/2)).mp (max_lt_iff.mp h₂).1).le
  have hlarge := ((div_lt_iff₀ hε).mp (max_lt_iff.mp h₂).2).le
  have hu : ∀ᶠ m : ℕ in atTop, ∀ z, S.F m z ≤ exp ((S.ν+1)*m) :=
    (S.M_sub.upper zero_lt_one).mono fun m hm z => (S.F_le m z).trans hm
  have hh := convolution_decay S.F_nonneg hu hδ he hq' hlarge (fun m => by
    rw [← Q_nat]; exact S.Q_lower hq' m)
  let a := min 1 (δ/4 * S.base)
  refine (S.Q_sub h₁).no_decay S.base_pos (show 0 < a by unfold a; positivity) ?_
  filter_upwards [(tendsto_multiple S.base_pos).eventually hh] with n hn
  refine S.combined hq' hsmall n (min_le_left _ _) ?_
  intro B hB hl
  have h₀ : -(δ/4)*(S.base*n:ℕ) ≤ -a*n := by
    push_cast
    rw [← mul_assoc,neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  exact (hn B hB hl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₀) (by positivity))
    (sum_nonneg fun z _ => pow_nonneg (S.F_nonneg _ _) _))

theorem ν_eq : S.ν = max 0 (log S.D.card - log S.P) := by
  apply le_antisymm _ (max_le S.ν_nonneg S.ν_mean)
  by_contra! h
  obtain ⟨hv,hg⟩ := max_lt_iff.mp h
  exact S.strict hv (by linarith)

/-- Second limit in Theorem 5.1. -/
theorem largest_class :
    Tendsto (fun n : ℕ => S.M n ^ (1 / (n:ℝ))) atTop
      (𝓝 (max 1 ((S.D.card:ℝ) / S.P))) := by
  convert S.M_sub.roots using 2
  change _ = exp S.ν
  rw [S.ν_eq, Real.exp_monotone.map_max, exp_zero, exp_sub, exp_log S.D_pos, exp_log S.P_pos]

end System
end EvenPowerDigits.Dim
