module

public import CountingV3.Multiplicity
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! Section 3, from the fixed-carry transform estimate to the averaged sum.
All norms in this file use counting measure. -/
namespace CountingV3
noncomputable section
open Real Finset Filter EvenPowerDigits
open scoped Classical

variable {α β : Type} [Fintype α]

def lp (f : α → ℝ) : ℝ := (∑ i, f i ^ q)^(1/q)

theorem minkowski (s : Finset β) (f : β → α → ℝ) (hf : ∀ b i, 0 ≤ f b i) :
    lp (fun i => ∑ b ∈ s, f b i) ≤ ∑ b ∈ s, lp (f b) := by
  induction s using Finset.induction_on with
  | empty => simp [lp,zero_rpow (show q ≠ 0 by norm_num [q]),
      zero_rpow (show q⁻¹ ≠ 0 by norm_num [q])]
  | @insert b s hb ih =>
    simp only [sum_insert hb]
    exact (Real.Lp_add_le_of_nonneg univ (by norm_num [q] : 1 ≤ q)
      (f := f b) (g := fun i => ∑ j ∈ s, f j i)
      (fun i _ => hf b i) (fun i _ => sum_nonneg fun j _ => hf j i)).trans
        (add_le_add le_rfl ih)

theorem lp_div (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c : ℝ} (hc : 0 < c) :
    lp (fun i => f i / c) = lp f / c := by
  unfold lp
  simp_rw [fun i => Real.div_rpow (hf i) hc.le q]
  rw [← sum_div,Real.div_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) q)
    (by positivity),one_div,Real.rpow_rpow_inv hc.le (by norm_num [q] : q ≠ 0)]

/-- Theorem 3.1 restricted to shift zero, the only shift needed here. -/
def TransformBound (ρ : ℝ) : Prop := ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, ∀ c : ℤ,
  lp (fun i => ‖transform s c i‖) ≤ ((5:ℝ)^s)^(1/q) * B * ρ^s

theorem restrict_lp (s h W : ℕ) (hW : ¬ 5 ∣ W) (c : ℤ) :
    lp (fun u => ‖transform s c (freq s h W u)‖) ≤
      cost s h * lp (fun i => ‖transform s c i‖) := by
  unfold lp cost
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity)
    (restrict_moment s h W hW (fun i => ‖transform s c i‖^q) (by intros; positivity))
    (by norm_num [q])

private theorem lp_bound {A B ρ σ : ℝ} (hr : 0 < ρ) (hrσ : 2.500001*ρ ≤ σ) (ha : 0 < A) (hb : 0 < B)
    (hw : ∀ s J₀ : ℕ, ((lowerWords s J₀).card : ℝ) ≤ A * 2.500001^s)
    (hg : ∀ s : ℕ, ∀ c : ℤ,
      lp (fun i => ‖transform s c i‖) ≤ ((5:ℝ)^s)^(1/q) * B * ρ^s)
    (s l J : ℕ) (hl : l ≤ s) :
    lp (reciprocal s l J) ≤
      (series * A * B) * ((5:ℝ)^s)^(1/q) * σ^s := by
  let W := lowerWords s (J % 10^s)
  let c := fun w => upperCarry s w - (↑(J / 10^s) : ℤ)
  let G := fun h w (u : Units5 s) => ‖transform s (c w) (freq s h w u)‖
  let H := fun h u => ∑ w ∈ W, G h w u
  let M := ((5:ℝ)^s)^(1/q) * B * ρ^s
  have hm : 0 ≤ M := by unfold M; positivity
  have hG (h w : ℕ) (u : Units5 s) : 0 ≤ G h w u := norm_nonneg _
  have hH (h : ℕ) (u : Units5 s) : 0 ≤ H h u := sum_nonneg fun w _ => hG h w u
  have hbound (h : ℕ) : lp (H h) ≤ cost s h * (A * 2.500001^s * M) := by
    have hc : 0 ≤ cost s h := by unfold cost; positivity
    calc
      _ ≤ ∑ w ∈ W, lp (G h w) := minkowski W _ (hG h)
      _ ≤ ∑ _w ∈ W, cost s h * M := sum_le_sum fun w hw' =>
        (restrict_lp s h w (mem_filter.mp hw').2 (c w)).trans
          (mul_le_mul_of_nonneg_left (hg _ _) hc)
      _ = W.card * (cost s h * M) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ A*2.500001^s * (cost s h * M) :=
        mul_le_mul_of_nonneg_right (hw _ _) (mul_nonneg hc hm)
      _ = _ := by ring
  let I := Ico 1 (5^l:ℕ)
  change lp (fun u => (∑ h ∈ I, H h u) / (5:ℝ)^l) ≤ _
  rw [lp_div _ (fun u => sum_nonneg fun h _ => hH h u) (by positivity), div_le_iff₀ (by positivity)]
  have hs := series_pos
  calc
    _ ≤ ∑ h ∈ I, lp (H h) := minkowski I H hH
    _ ≤ ∑ h ∈ I, cost s h * (A * 2.500001^s * M) := sum_le_sum fun h _ => hbound h
    _ = (∑ h ∈ I, cost s h) * (A * 2.500001^s * M) := by rw [sum_mul]
    _ ≤ series * 5^l * (A * 2.500001^s * M) :=
      mul_le_mul_of_nonneg_right (cost_sum s l hl) (by positivity)
    _ = series*A*B * ((5:ℝ)^s)^(1/q) * (2.500001*ρ)^s * 5^l := by
      unfold M
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr

theorem card_ratio (s : ℕ) : (5:ℝ)^s ≤ 2 * Fintype.card (Units5 s) := by
  rw [ZMod.card_units_eq_totient]
  cases s with
  | zero => norm_num
  | succ s =>
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5),pow_succ]
    norm_num
    linarith only [show (0:ℝ) ≤ 5^s by positivity]

theorem averaged_sum {p ρ σ : ℝ} (hp : 1 ≤ p) (hr : 0 < ρ) (hrσ : 2.500001*ρ ≤ σ)
    (h : TransformBound ρ) : AveragedSum p σ := by
  obtain ⟨B,hB,hg⟩ := h
  obtain ⟨A,hA,hw⟩ := lower_count
  have hs := series_pos
  refine ⟨2 * (series*A*B)^q,by positivity,Eventually.of_forall ?_⟩
  intro X T _
  let s := t p X
  have hl : L p X ≤ s := Nat.le_floor
    (le_mul_of_one_le_left (by positivity) hp)
  have h₁ := lp_bound hr hrσ hA hB hw hg s _ (shift T) hl
  have hσ : 0 < σ := lt_of_lt_of_le (by positivity) hrσ
  have h₂ := Real.rpow_le_rpow (show 0 ≤ lp (reciprocal s _ (shift T)) from
    Real.rpow_nonneg (sum_nonneg fun u _ => Real.rpow_nonneg (reciprocal_nonneg _ _ _ u) _) _)
      h₁ (by norm_num [q] : 0 ≤ q)
  have hn : 0 ≤ ∑ u, reciprocal s (L p X) (shift T) u ^ q :=
    sum_nonneg fun u _ => Real.rpow_nonneg (reciprocal_nonneg _ _ _ u) _
  rw [lp,one_div,Real.rpow_inv_rpow hn (by norm_num [q] : q ≠ 0),
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow (by positivity) (by norm_num [q] : q ≠ 0)] at h₂
  refine h₂.trans ?_
  calc
    _ ≤ (series*A*B)^q * (2 * Fintype.card (Units5 s)) * ((σ:ℝ)^s)^q := by
      gcongr
      exact card_ratio s
    _ = _ := by unfold s; ring

end
end CountingV3
