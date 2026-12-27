import CountingV3.Contractions
import CountingV3.Transfer

/-! Section 4. Separate the analytic block and valuation estimates from the
optimization and summation over the valuations. -/
namespace CountingV3
noncomputable section
open Real Finset Filter EvenPowerDigits

def places (l : ℕ) := ⌊3.82255 * (l:ℝ)⌋₊

def digitProduct (s : ℕ) (y : ℝ) : ℂ :=
  ∏ i ∈ range s, ∑ d ∈ range 5, Complex.exp (2*Real.pi*Complex.I*d*10^i*y)

def liftAbs (s : ℕ) (x : ℝ) : ℝ :=
  (∑ v ∈ range (2^s), ‖digitProduct s ((x+5^s*v)/10^s)‖) / 2^s

def primitive (l J₀ : ℕ) (C : Units5 (places l)) (x : ℝ) : ℝ :=
  (∑ h ∈ (Icc 1 (5^l:ℕ)).filter (fun h => ¬ 5 ∣ h),
    ∑ W ∈ lowerWords (places l) J₀,
      liftAbs (places l) (x + (freqAt C h W).val)) / (5:ℝ)^l
where
  freqAt {s : ℕ} (u : Units5 s) (h W : ℕ) := u.val * h * (W : ZMod (5^s))⁻¹

def listed (b u v : ℝ) : Prop :=
  (b = 4.431 ∧ u = 5.0668 ∧ v = 3.2034) ∨
  (b = 4.452 ∧ u = 4.9151 ∧ v = 3.2756) ∨
  (b = 4.479 ∧ u = 4.7379 ∧ v = 3.3702) ∨
  (b = 4.552 ∧ u = 4.3391 ∧ v = 3.5728) ∨
  (b = 4.6696 ∧ u = 3.86797 ∧ v = 3.82626)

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

def tailBase : ℝ := 3 * 2.500001 * (4.6696:ℝ)^((3.82255:ℝ)-1) / 5

/-- The reduction at valuation v, allowing the maximizing coefficient and
shift to depend on v. The argument J₀ stays fixed during the summation. -/
def ValuationEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ᶠ X : ℝ in atTop, ∀ T ⊆ range (2*t 3.82255 X),
    ∀ C, ∃ c : (l : ℕ) → Units5 (places l), ∃ x : ℕ → ℝ,
      freqSum 3.82255 X T C ≤ A * ∑ v ∈ range (L 3.82255 X),
        let l := L 3.82255 X - v
        ((v:ℝ)+1)^d * tailBase^v *
          primitive l (shift T % 10^t 3.82255 X) (c l) (x l)

theorem tail_lt : tailBase ≤ 0.528 * R 3.82255 := by
  rw [← div_le_iff₀ (posR _),tailBase,div_div]
  exact valuation_ratio.le

private theorem series_bound (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (∑ v ∈ range n, ((v:ℝ)+1)^d * (0.528:ℝ)^v) ≤ M := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d
      (show ‖(0.528:ℝ)‖ < 1 by rw [Real.norm_of_nonneg (by norm_num)]; norm_num)
  have hg := ((summable_nat_add_iff 1).mpr h).mul_right (0.528:ℝ)⁻¹
  have hf : Summable (fun v : ℕ => ((v:ℝ)+1)^d * (0.528:ℝ)^v) := by
    apply hg.congr
    intro v
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  exact ⟨max 1 (∑' v : ℕ, ((v:ℝ)+1)^d * (0.528:ℝ)^v),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n =>
    le_trans (hf.sum_le_tsum (range n) (by intros; positivity)) (le_max_right _ _)⟩

theorem uniform_sum (h : Balanced) (g : ValuationEstimate) : UniformSum := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨A,hA,d,g⟩ := g
  obtain ⟨M,hM,hm⟩ := series_bound d
  refine ⟨A * M * B,by positivity,?_⟩
  filter_upwards [g] with X hg
  intro T hT C
  obtain ⟨c,x,hc⟩ := hg T hT C
  let n := L 3.82255 X
  have hp := posR 3.82255
  refine hc.trans ?_
  rw [mul_assoc (A*M) B,mul_assoc A M]
  apply mul_le_mul_of_nonneg_left _ hA.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm n) (by positivity : 0 ≤ B * R 3.82255^n))
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  have hlt : v < n := mem_range.mp hv
  have ht : 0 < tailBase := by unfold tailBase; positivity
  dsimp only
  refine (mul_le_mul_of_nonneg_left (h (n-v) (by omega) _ _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le tail_lt v) (by positivity)) (by positivity)).trans ?_
  rw [mul_pow]
  have he : R 3.82255^v * R 3.82255^(n-v) = R 3.82255^n := by
    rw [← pow_add,Nat.add_sub_of_le hlt.le]
  exact le_of_eq (by convert congrArg (fun z : ℝ => ((v:ℝ)+1)^d * 0.528^v * B * z) he using 1 <;> ring)

end
end CountingV3
