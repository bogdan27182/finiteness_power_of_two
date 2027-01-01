module

public import CountingV3.Average
public import Mathlib.Analysis.Complex.JensenFormula

@[expose] public section


/-! Interpolation on the disk by multiplying rotated copies. A scalar
mean inequality for every positive exponent, including exponents below
one, lets us apply weighted AM-GM to the coordinates on the boundary. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset Metric MeromorphicOn
open scoped Classical
set_option maxHeartbeats 1300000

theorem jensen {f : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) (h : f 0 ≠ 0) :
    log ‖f 0‖ ≤ circleAverage (fun z => log ‖f z‖) 0 1 := by
  have hf : AnalyticOnNhd ℂ f (closedBall 0 |(1:ℝ)|) := fun z _ => ha z
  rw [hf.circleAverage_log_norm h]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ closedBall (0:ℂ) |(1:ℝ)|
  · have hn : ‖(0:ℂ)-u‖ ≤ 1 := by simpa [mem_closedBall,dist_eq_norm'] using hu
    apply mul_nonneg (mod_cast hf.divisor_nonneg u)
    rw [one_mul,log_inv]
    exact neg_nonneg.mpr (log_nonpos (norm_nonneg _) hn)
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

/-- A scaled logarithm minorizes the normalized positive power, even at
a boundary zero where the library defines log 0 to be zero. -/
private theorem tangent {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (x : ℝ) (hx : 0 ≤ x) :
    (b^r * r) * log (exp (1/r)/b*x) ≤ x^r := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,mul_zero,log_zero,mul_zero,zero_rpow hr.ne']
  have hu := log_le_sub_one_of_pos (rpow_pos_of_pos (div_pos h hb) r)
  rw [log_rpow (by positivity),log_div h.ne' hb.ne',div_rpow h.le hb.le] at hu
  rw [log_mul (by positivity) h.ne',log_div (by positivity) hb.ne',log_exp]
  have hv := (le_div_iff₀ (rpow_pos_of_pos hb r)).mp (le_sub_iff_add_le.mp hu)
  refine le_trans (le_of_eq ?_) hv
  field_simp
  ring

theorem power_mean {f : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ f z) {r : ℝ} (hr : 0 < r) :
    ‖f 0‖^r ≤ circleAverage (fun z => ‖f z‖^r) 0 1 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  have hi : CircleIntegrable (fun z => ‖f z‖^r) 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    exact (hc.norm.rpow_const (fun _ => Or.inr hr.le)).continuousOn
  by_cases h : f 0 = 0
  · rw [h,norm_zero,zero_rpow hr.ne',← circleAverage_const (0:ℝ) (0:ℂ) 1]
    exact circleAverage_mono (ContinuousOn.circleIntegrable zero_le_one continuousOn_const)
      hi (fun _ _ => by positivity)
  have hb := norm_pos_iff.mpr h
  let a := exp (1/r) / ‖f 0‖
  have hap : 0 < a := by unfold a; positivity
  let g := fun z => (a:ℂ) * f z
  have hg (z : ℂ) : AnalyticAt ℂ g z := analyticAt_const.mul (ha z)
  have hg' : g 0 ≠ 0 := mul_ne_zero (by exact_mod_cast hap.ne') h
  have hgi : CircleIntegrable (fun z => log ‖g z‖) 0 1 :=
    (show AnalyticOnNhd ℂ g (sphere 0 |(1:ℝ)|) from fun z _ => hg z).meromorphicOn.circleIntegrable_log_norm
  let b := ‖f 0‖^r * r
  calc
    _ = b * log ‖g 0‖ := by
      rw [show ‖g 0‖ = exp (1/r) by
        rw [show g 0 = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hap]
        exact div_mul_cancel₀ _ hb.ne',log_exp]
      unfold b
      field_simp
    _ ≤ b * circleAverage (fun z => log ‖g z‖) 0 1 :=
      mul_le_mul_of_nonneg_left (jensen hg hg') (by unfold b; positivity)
    _ = circleAverage (b • (fun z => log ‖g z‖)) 0 1 := by rw [circleAverage_smul,smul_eq_mul]
    _ ≤ _ := by
      refine circleAverage_mono hgi.const_smul hi (fun z _ => ?_)
      simp only [Pi.smul_apply,smul_eq_mul,g,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hap]
      exact tangent hr hb _ (norm_nonneg _)

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem vector_mean (F : ι → ℂ → ℂ) (ha : ∀ i z, AnalyticAt ℂ (F i) z)
    {r B : ℝ} (hr : 0 < r)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → (∑ i, ‖F i z‖^r) ≤ B) :
    (∑ i, ‖F i 0‖^r) ≤ B := by
  let g := fun i z => ‖F i z‖^r
  have h (i : ι) (_ : i ∈ @univ ι _) : CircleIntegrable (g i) 0 1 := by
    have hc := continuous_iff_continuousAt.mpr (fun z => (ha i z).continuousAt)
    exact ContinuousOn.circleIntegrable zero_le_one
      (hc.norm.rpow_const fun _ => Or.inr hr.le).continuousOn
  refine (sum_le_sum (s := univ) (fun i _ => power_mean (ha i) hr)).trans ?_
  rw [← circleAverage_sum h]
  refine circleAverage_mono_on_of_le_circle (CircleIntegrable.sum _ h) fun z hz => ?_
  rw [Finset.sum_apply]
  exact hb z (by simpa using hz)

omit [Fintype J] in
private theorem pow_prod (s : Finset J) (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) (r : ℝ) :
    (∏ j ∈ s, f j)^r = ∏ j ∈ s, (f j)^r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj,Real.mul_rpow (hf _) (prod_nonneg fun _ _ => hf _),ih]

/-- At each boundary point the norm orders can be assigned to different
rotations. Only the sum of their reciprocals and the product of their
rates matter. -/
theorem geometric (f : ι → J → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) {r : ℝ} (hr : 0 < r)
    (hs : ∑ j, r / p j = 1) {M : ℝ} (hm : ∀ j, (∑ i, (f i j)^p j) ≤ M) :
    (∑ i, (∏ j, f i j)^r) ≤ M := by
  calc
    _ ≤ ∑ i, ∑ j, (r / p j) * (f i j)^p j := by
      refine sum_le_sum fun i _ => ?_
      have h := Real.geom_mean_le_arith_mean_weighted univ (fun j => r / p j)
        (fun j => (f i j)^p j) (fun j _ => div_nonneg hr.le (hp j).le)
        hs (fun j _ => Real.rpow_nonneg (hf i j) _)
      rw [pow_prod _ _ (hf i)]
      refine le_trans (le_of_eq ?_) h
      refine prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_mul (hf i j),mul_div_cancel₀ _ (hp j).ne']
    _ = ∑ j, (r/p j) * (∑ i, (f i j)^p j) := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ j, (r/p j) * M := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hm j) (div_nonneg hr.le (hp j).le)
    _ = M := by rw [← sum_mul,hs,one_mul]

theorem rotated {n : ℕ} (hn : 0 < n) (a : Fin n → ℂ) (V : ι → ℂ → ℂ)
    (ha : ∀ i z, AnalyticAt ℂ (V i) z)
    {M ρ : ℝ} (hm : 0 ≤ M) (hρ : 0 < ρ)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ∃ p β : Fin n → ℝ, (∀ j, 0 < p j) ∧ (∀ j, 0 < β j) ∧
        ∑ j, q/n / p j = 1 ∧ (∏ j, β j) ≤ ρ^n ∧
        ∀ j, ∑ i, (‖V i (a j*z)‖ / β j)^(p j) ≤ M) :
    ∑ i, ‖V i 0‖^q ≤ M * ρ^q := by
  let F := fun i z => ∏ j, V i (a j*z)
  have han (i : ι) (z : ℂ) : AnalyticAt ℂ (F i) z :=
    Finset.analyticAt_fun_prod _ fun j _ => (ha i _).comp (analyticAt_const.mul analyticAt_id)
  let r := q/n
  have hr : 0 < r := div_pos (by norm_num [q]) (by positivity)
  have pow (x : ℝ) (hx : 0 ≤ x) : (x^n)^r = x^q := by
    rw [← Real.rpow_natCast_mul hx,show (n:ℝ)*r = q by unfold r; field_simp]
  have h₀ (i : ι) : ‖V i 0‖^q = ‖F i 0‖^r := by
    simp only [F,mul_zero,prod_const,card_univ,Fintype.card_fin,norm_pow,pow _ (norm_nonneg _)]
  simp_rw [h₀]
  refine vector_mean F han hr (fun z hz => ?_)
  obtain ⟨p,β,hp,hβ,hs,hb',h⟩ := hb z hz
  have hg := geometric (fun i j => ‖V i (a j*z)‖ / β j)
    (fun i j => div_nonneg (norm_nonneg _) (hβ j).le) p hp hr hs h
  have he (i : ι) : (∏ j, ‖V i (a j*z)‖ / β j)^r =
      ‖F i z‖^r / (∏ j, β j)^r := by
    unfold F
    rw [prod_div_distrib,norm_prod,div_rpow (by positivity) (prod_pos fun j _ => hβ j).le]
  simp_rw [he] at hg
  rw [← sum_div,div_le_iff₀ (rpow_pos_of_pos (prod_pos fun j _ => hβ j) _)] at hg
  exact hg.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    (prod_pos fun j _ => hβ j).le hb' hr.le).trans (pow ρ hρ.le).le) hm)

end
end CountingV3.Disc
