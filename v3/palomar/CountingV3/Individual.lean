module

public import CountingV3.Contractions
public import CountingV3.Transfer

@[expose] public section

/-! Section 4. Optimization of the analytic estimate for unit frequencies. -/
namespace CountingV3
noncomputable section
open Real Finset Filter EvenPowerDigits

def places (l : ℕ) := ⌊3.82255 * (l:ℝ)⌋₊

def primitive (l J₀ : ℕ) (C : Units5 (places l)) (x : ℝ) : ℝ :=
  (∑ h ∈ (Icc 1 (5^l:ℕ)).filter (fun h => ¬ 5 ∣ h),
    ∑ W ∈ lowerWords (places l) J₀,
      liftAbs (places l) (x + (freqAt C h W).val)) / (5:ℝ)^l
where
  freqAt {s : ℕ} (u : Units5 s) (h W : ℕ) := u.val * h * (W : ZMod (5^s))⁻¹

theorem listed_bound {b u v : ℝ} (h : listed b u v) : satisfies b u v := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5

/-- Estimate just before maximizing F. Select a largest contribution and
absorb the polynomial number of parts into the power of l. -/
def BlockEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ l : ℕ, 1 ≤ l → ∀ J₀ C x,
    ∃ b u v y : ℝ, listed b u v ∧ 0 ≤ y ∧
      primitive l J₀ C x ≤ A * (l:ℝ)^d * exp (l * score b u v y (fraction u y))

def Balanced : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, 1 ≤ l → ∀ J₀ C x,
    primitive l J₀ C x ≤ B * R 3.82255 ^ l

theorem balanced (h : BlockEstimate) : Balanced := by
  obtain ⟨A,hA,d,h⟩ := h
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one d (exp_pos (-0.000004)).le
    (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨B,hB⟩ := hh.bddAbove_range
  have hpos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨A * max 1 B,by positivity,?_⟩
  intro l hl J₀ C x
  obtain ⟨b,u,v,y,hr,hy,hc⟩ := h l hl J₀ C x
  have hF := listed_bound hr y _ (fraction_feasible hy u)
  have he : exp (score b u v y (fraction u y)) ≤ exp (-0.000004) * R 3.82255 := by
    have hh' := exp_le_exp.mpr hF.le
    rwa [sub_eq_neg_add,exp_add,exp_log (posR _)] at hh'
  have hb : (l:ℝ)^d * exp (-0.000004)^l ≤ max 1 B :=
    le_trans (hB (Set.mem_range_self l)) (le_max_right _ _)
  rw [exp_nat_mul] at hc
  refine hc.trans ?_
  calc
    _ ≤ A * (l:ℝ)^d * (exp (-0.000004) * R 3.82255)^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he l) (by positivity)
    _ = A * ((l:ℝ)^d * exp (-0.000004)^l) * R 3.82255 ^ l := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le)
      (pow_pos (posR _) _).le

end
end CountingV3
