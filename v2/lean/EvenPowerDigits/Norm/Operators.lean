import EvenPowerDigits.Norm.Branches

namespace EvenPowerDigits.Norms

open Finset Moment

variable {d k m i r b : ℕ} {W : ℕ → ℝ} {V F : ℕ → ℕ → ℝ} {t : ℝ}

noncomputable def R₄ (d m : ℕ) (W : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (i r : ℕ) :=
  (∑ b ∈ range 5, branch d m W V i r b ^ 4)^((4:ℝ)⁻¹)

noncomputable def Rmax (d m : ℕ) (W : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (i r : ℕ) :=
  (range 5).sup' (by simp) (branch d m W V i r)

theorem R₄_nonneg : 0 ≤ R₄ d m W V i r := by unfold R₄; positivity

theorem R₄_pow :
    R₄ d m W V i r ^ 4 = ∑ b ∈ range 5, branch d m W V i r b ^ 4 := by
  rw [R₄,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
    inv_mul_cancel₀ (by norm_num),Real.rpow_one]

theorem E₄_step (hc : Covers m W) (hi : i < m) (d k r : ℕ) :
    E₄ d (k+1) m i r ≤ R₄ d m W (E₄ d k m) i r := by
  refine E_le hi R₄_nonneg (fun t ht => ?_)
  rw [R₄_pow]
  let a := liftAt (d+1) r
  let S := range (5^(k+1))
  have ha (x) (_ : x ∈ S) : a x ≡ r [ZMOD 5^(d+1)] := lift_congr _ _ _
  have hm : Repetitions 1 (d+1+k+1) S a := no_repetition _ _ _
  obtain ⟨f,hf,he⟩ := split_lift ha
  unfold fourth
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_le_sum fun b _ => branch_fourth hc hi ht (hm.subset (filter_subset _ _)) ?_
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  rw [← hb]
  exact he x hx

theorem Emax_step (hc : Covers m W) (hi : i < m) (d k r : ℕ) :
    Emax d (k+1) m i r ≤ Rmax d m W (Emax d k m) i r := by
  refine P_le hi (fun t ht y hy => ?_)
  let a := liftAt (d+1) r
  have ha (x) (_ : x ∈ range (5^(k+1))) : a x ≡ r [ZMOD 5^(d+1)] := lift_congr _ _ _
  obtain ⟨f,hf,he⟩ := split_lift ha
  exact (branch_peak hc hi ht (he y hy) k).trans (le_sup' _ (hf y hy))

def Below (d m : ℕ) (V F : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < m, ∀ r < 5^(d+1), V i r ≤ F i r

theorem branch_mono (hc : Covers m W) (hi : i < m) (hm : Below d m V F) (r b : ℕ) :
    branch d m W V i r b ≤ branch d m W F i r b := by
  have h (z : ℕ) (hz : z < 10) : i+m*z < 10*m ∧ (i+m*z)/10 < m := by
    have hh := Nat.mul_le_mul_left m (show z ≤ 9 by omega)
    constructor <;> omega
  have hz := Nat.mod_lt r (by decide : 0 < 5)
  obtain ⟨hx,hx'⟩ := h (r%5) (by omega)
  obtain ⟨hy,hy'⟩ := h (r%5+5) (by omega)
  exact add_le_add (mul_le_mul_of_nonneg_left (hm _ hx' _ (next_lt _ _ _ _)) (hc.nonneg hx))
    (mul_le_mul_of_nonneg_left (hm _ hy' _ (next_lt _ _ _ _)) (hc.nonneg hy))

theorem branch_nonneg (hc : Covers m W) (hi : i < m)
    (hv : Below d m (fun _ _ => 0) V) (r b : ℕ) : 0 ≤ branch d m W V i r b := by
  simpa only [branch,mul_zero,add_zero] using branch_mono hc hi hv r b

theorem R₄_mono (hc : Covers m W) (hv : Below d m (fun _ _ => 0) V) (hm : Below d m V F) :
    Below d m (R₄ d m W V) (R₄ d m W F) := by
  intro i hi r _
  exact Real.rpow_le_rpow (by positivity)
    (sum_le_sum fun b _ => pow_le_pow_left₀ (branch_nonneg hc hi hv r b)
      (branch_mono hc hi hm _ _) 4) (by positivity)

theorem Rmax_mono (hc : Covers m W) (hm : Below d m V F) :
    Below d m (Rmax d m W V) (Rmax d m W F) := by
  intro i hi r _
  exact sup'_le _ _ (fun b hb => (branch_mono hc hi hm r b).trans (le_sup' _ hb))

theorem branch_mul (c : ℝ) :
    branch d m W (fun i r => c*V i r) i r b = c*branch d m W V i r b := by
  simp only [branch]
  ring

theorem R₄_mul {c : ℝ} (hc : 0 ≤ c) :
    R₄ d m W (fun i r => c*V i r) i r = c*R₄ d m W V i r := by
  have hh : 0 ≤ c*R₄ d m W V i r := mul_nonneg hc R₄_nonneg
  apply (pow_left_inj₀ R₄_nonneg hh (by decide : (4:ℕ) ≠ 0)).mp
  rw [R₄_pow,mul_pow,R₄_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [branch_mul,mul_pow]

theorem Rmax_mul {c : ℝ} (hc : 0 ≤ c) :
    Rmax d m W (fun i r => c*V i r) i r = c*Rmax d m W V i r := by
  apply le_antisymm
  · refine sup'_le _ _ (fun b hb => ?_)
    rw [branch_mul]
    exact mul_le_mul_of_nonneg_left (le_sup' _ hb) hc
  obtain ⟨b,hb,h⟩ := exists_mem_eq_sup' (show (range 5).Nonempty by simp) (branch d m W V i r)
  rw [Rmax,Rmax,h,← branch_mul]
  exact le_sup' _ hb

end EvenPowerDigits.Norms
