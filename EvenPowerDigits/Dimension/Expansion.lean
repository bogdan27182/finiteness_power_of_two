module

public import EvenPowerDigits.Dimension.Growth

@[expose] public section


/-! Isolating the exponential growth of sumsets of heavy leaves. The
number of summands is fixed before the depth tends to infinity. -/

namespace EvenPowerDigits.Dim

open Finset Filter Real
open scoped Pointwise

theorem eventually_linear {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < a*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c/a))] with n hn
  exact (div_lt_iff₀' ha).mp hn

theorem nsmul_mono {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Finset G} (h : A ⊆ B) (k : ℕ) : k • A ⊆ k • B := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,succ_nsmul]; exact add_subset_add ih h

variable {P : ℕ} [NeZero P] {W : (t : ℕ) → Level P t → ℝ} {ν d η : ℝ}

/-- The growth conclusion holds for every subset of the leaves above a
single mass threshold and every large set of summands. -/
theorem expands {p e : ℕ} (hp : p.Prime) (he : P = p^e) (hη : 0 < η)
    (hg : 0 < ν + log P - d)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ C, TreeBounds P W (ν+ε) d C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ m : ℕ in atTop,
      ∀ X Y : Finset (Level P m), X.Nonempty → Y.Nonempty →
      (∀ a ∈ X, exp ((ν-ε)*m) ≤ W m a) → η*m ≤ log Y.card →
      exp (ε*m) * X.card ≤ ((X+k • Y).card:ℝ) := by
  let g := ν + log P - d
  let a := exp (η/2)
  have ha : 1 < a := one_lt_exp_iff.mpr (by positivity)
  have hP : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  let b := P/(a-1)+2
  have ha' := sub_pos.mpr ha
  have hb : 1 < b := by unfold b; linarith [show 0 < (P:ℝ)/(a-1) by positivity]
  have hb' : (P:ℝ) ≤ (a-1)*b := by
    unfold b
    rw [mul_add,mul_div_cancel₀ _ ha'.ne']
    linarith
  have hl := log_pos hb
  let ε := (η/2 / log b) * g / 8
  have hg' : 0 < g := hg
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC⟩ := hw ε hε
  obtain ⟨s,hs⟩ := exists_nat_gt (max 0 ((log P + C)/(g/2)))
  have hs₀ : 0 < (s:ℝ) := (le_max_left _ _).trans_lt hs
  have hs' : 1 ≤ s := Nat.cast_pos.mp hs₀
  have h₀ : log P + C < (s:ℝ) * (g/2) :=
    (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hs)
  have hn : 0 < P := Nat.cast_pos.mp hP
  refine ⟨ε,hε,P^s,pow_pos hn _,?_⟩
  filter_upwards [eventually_linear hε (C+s*(g/2))] with m hm
  intro X Y hx hy hw' hY
  obtain ⟨Z,hz,hZ,J,hj,hsp,hj'⟩ := many_splits hy hs' ha hb hb'
  have hc := sumset_lower hC hw' hx (hZ.nsmul (n := P^s)) hs' hj
    (fun i hi => fill_splits hp he hs' (hj.upper i hi) (hsp i hi))
  refine le_trans ?_ (hc.trans (Nat.cast_le.mpr (card_le_card
    (add_subset_add Subset.rfl (nsmul_mono hz _)))))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  rw [show log a = η/2 from log_exp _] at hj'
  have h₁ : (η/2/log b) * m ≤ s * (J.card+1:ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hl]
    linarith only [hY,hj']
  have h₂ : 4*ε*m ≤ s*(J.card+1:ℝ)*(g/2) := by
    unfold ε
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ g by positivity)]
  have h₃ : (s:ℝ)*(g/2) ≤ s*(ν+ε+log P-d)-log P-C := by
    unfold g at *
    linarith only [h₀,mul_pos hs₀ hε]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg J.card),hm]

end EvenPowerDigits.Dim
