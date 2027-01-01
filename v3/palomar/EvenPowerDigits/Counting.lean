module

public import EvenPowerDigits.Shifts

@[expose] public section


/-! From uniform bounds on shifted digit tests to a bound for the full sequence. -/

namespace EvenPowerDigits

open Finset Filter

/-- All shifts share one constant and one starting index. -/
def UniformEstimate (S : ℕ → Finset ℕ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ,
    ((tested l (S l) τ).card : ℝ) ≤ C * r^l

/-- The counting estimate for every fixed K, including real cutoffs. -/
def CountingBound (e : ℝ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    (powerCount K ⌊X⌋₊ : ℝ) ≤ C * X^e

/-- The exponent m=0 contributes at most one. For each m>0 the unique
scale covering it is l = floor(log₅ m). -/
theorem sum_windows (K X n : ℕ) (hx : X ≤ 5^n) :
    powerCount K X ≤ (∑ l ∈ range n, (good K l).card) + 1 := by
  let A := (range n).biUnion (good K)
  have hc : powerCount K X ≤ (insert 0 A).card := by
    unfold powerCount
    apply card_le_card_of_injOn (fun a => a-1)
    · intro a ha
      obtain ⟨hb,hk⟩ := mem_filter.mp ha
      obtain ⟨ha',haX⟩ := mem_Icc.mp hb
      cases a with
      | zero => omega
      | succ m =>
        change m ∈ insert 0 A
        by_cases hm : m = 0
        · exact mem_insert.mpr (.inl hm)
        refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨Nat.log 5 m,
          mem_range.mpr (Nat.log_lt_of_lt_pow hm (by omega)), ?_⟩))
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self _ hm,
          Nat.lt_pow_succ_log_self (by decide) _⟩, (power_digit_bound_iff m K).mp hk⟩
    · intro a ha b hb he
      have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
      have hb' := (mem_Icc.mp (mem_filter.mp hb).1).1
      dsimp at he
      omega
  exact hc.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))

/-- The strict gap r < R absorbs all polynomial losses in the number of shifts.
The finite set of exceptional scales is included in the resulting constant. -/
theorem good_geometric {S : ℕ → Finset ℕ} {r R : ℝ}
    (hs : ∀ l, (S l).card ≤ 2*(l+1)) (hu : UniformEstimate S r)
    (hr : 0 < r) (hgap : r < R) (K : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ l : ℕ, ((good K l).card : ℝ) ≤ B * R^l := by
  obtain ⟨C,hC,hu⟩ := hu
  have hR : 0 < R := hr.trans hgap
  let u := fun l => ((good K l).card : ℝ) / R^l
  have hlim : Tendsto u atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one K (div_nonneg hr.le hR.le)
      ((div_lt_one hR).mpr hgap)).const_mul (5^K * C)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun l => by dsimp [u]; positivity)) ?_
    filter_upwards [hu, eventually_ge_atTop (1 : ℕ)] with l hl hl1
    have hs' : ((S l).card : ℝ) + 1 ≤ 5*l := by
      exact_mod_cast (show (S l).card + 1 ≤ 5*l by have := hs l; omega)
    dsimp [u]
    calc
      _ ≤ ((5*(l:ℝ))^K * (C * r^l)) / R^l := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (good_le K l (S l) (by positivity) hl).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs' K) (by positivity))
      _ = _ := by rw [div_pow, mul_pow]; ring
  obtain ⟨B,hB⟩ := hlim.bddAbove_range
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun l => ?_⟩
  exact (div_le_iff₀ (by positivity : 0 < R^l)).mp
    (le_trans (hB (Set.mem_range_self l)) (le_max_right _ _))

theorem counting_of_uniform {S : ℕ → Finset ℕ} {r e : ℝ}
    (hs : ∀ l, (S l).card ≤ 2*(l+1)) (hu : UniformEstimate S r)
    (hr : 0 < r) (he : 0 < e) (hgap : r < (5:ℝ)^e) : CountingBound e := by
  intro K
  let R := (5:ℝ)^e
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) he
  have hp := sub_pos.mpr hR
  obtain ⟨B,hB,h⟩ := good_geometric hs hu hr hgap K
  refine ⟨B * R / (R-1) + 1, by positivity, ?_⟩
  intro X hx
  let l := Nat.log 5 ⌊X⌋₊
  have hx1 : 1 ≤ X := by linarith
  have hl : R^l ≤ X^e := by
    have hl' : ((5:ℝ)^l) ≤ X := by
      have hf := Nat.pow_log_le_self 5 (Nat.floor_pos.mpr hx1).ne'
      exact le_trans (by exact_mod_cast hf : (5:ℝ)^l ≤ ↑⌊X⌋₊) (Nat.floor_le (by linarith))
    dsimp [R]
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm e, Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hl' he.le
  have hsum := sum_windows K ⌊X⌋₊ (l+1) (Nat.lt_pow_succ_log_self (by decide : 1 < 5) _).le
  calc
    _ ≤ (∑ i ∈ range (l+1), ((good K i).card : ℝ)) + 1 := by exact_mod_cast hsum
    _ ≤ (∑ i ∈ range (l+1), B * R^i) + 1 := by gcongr with i; exact h i
    _ = B * ((R^(l+1) - 1) / (R - 1)) + 1 := by rw [← mul_sum, geom_sum_eq hR.ne']
    _ ≤ B * ((X^e * R) / (R - 1)) + X^e := by
      rw [pow_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        ((sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right hl (by positivity)))
        hp.le) hB.le) (Real.one_le_rpow hx1 he.le)
    _ = _ := by ring

end EvenPowerDigits
