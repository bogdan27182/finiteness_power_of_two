import EvenPowerDigits.Dimension.Expansion
import EvenPowerDigits.Dimension.BalogSzemeredi
import EvenPowerDigits.Dimension.Plunnecke

/-! Large additive energy forces slow growth under repeated sums. Combining
this with the growth of heavy leaves gives exponential energy decay. -/

namespace EvenPowerDigits.Dim

open Finset Filter Real
open scoped Pointwise

private theorem cost_exponential {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, 2 * cost (exp (-δ*m)) r ≤ exp (a*m) := by
  let c := (12:ℝ) * ((2^r:ℕ):ℝ)
  let δ := (a/2)/c
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_linear (show 0 < a/2 by positivity)
    (log 2 + log 589824 + c*log 4)] with m hm
  unfold cost
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_div (by positivity) (by positivity),log_exp,log_exp,
    Nat.cast_ofNat]
  have he : c*δ = a/2 := mul_div_cancel₀ _ hc.ne'
  unfold c at hm he
  linarith only [hm,congrArg (fun x : ℝ => x*m) he]

variable {P : ℕ} [NeZero P] {η ε : ℝ} {k : ℕ}

theorem slow_growth (P : ℕ) [NeZero P] (hη : 0 < η) (hε : 0 < ε) (hk : 1 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ A B : Finset (Level P m), A.Nonempty → B.Nonempty →
      2*η*m ≤ log B.card →
      exp (-δ*m) * A.card * B.card^2 ≤ energy A B →
      ∃ X ⊆ A, ∃ Y : Finset (Level P m), X.Nonempty ∧ Y.Nonempty ∧
        η*m ≤ log Y.card ∧ ((X+k • Y).card:ℝ) < exp (ε*m) * X.card := by
  let a := min η (ε/(4*k))
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have ha : 0 < a := by unfold a; positivity
  have h₀ : a ≤ η := min_le_left _ _
  have h₁ : a * (4*k) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨r,hr⟩ := exists_nat_gt (log P / (a/4))
  have hr' := (div_lt_iff₀' (by positivity : 0 < a/4)).mp hr
  obtain ⟨δ,hδ,hd⟩ := cost_exponential ha r
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with m hcost hm
  intro A B hA hB hl he
  let α := exp (-δ*m)
  let T := exp (a*m/4)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hα : 0 < α := exp_pos _
  have hu : α ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hc : 1 ≤ cost α r := cost_ge hα hu _
  have hc' : 0 < cost α r := by linarith
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have hT' : (A.card:ℝ) ≤ T^r * B.card := by
    have hh : (A.card:ℝ) ≤ (P:ℝ)^m := by
      exact_mod_cast (card_le_univ A).trans_eq (ZMod.card (P^m))
    refine hh.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ B.card from card_pos.mpr hB))))
    have hp : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    unfold T
    rw [Real.log_pow,Real.log_pow,Real.log_exp]
    linarith only [mul_lt_mul_of_pos_right hr' hm']
  obtain ⟨U,hU,Y,hb,hy,hd'⟩ := small_sumsets hA hB hα hu he hT hT'
  have hu' : U.Nonempty := card_pos.mp (by
    have := size_pos hA
    exact_mod_cast lt_of_lt_of_le (show 0 < (A.card:ℝ)/cost α r by positivity) hb)
  have hy' : Y.Nonempty := card_pos.mp (by
    have := size_pos hB
    exact_mod_cast lt_of_lt_of_le (show 0 < (B.card:ℝ)/cost α r by positivity) hy)
  have ht : 0 < T := by linarith
  obtain ⟨X,hx,hx',hs⟩ := plunnecke hu' (by positivity) hd' k
  have hX : X.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < X.card from lt_trans (half_pos (size_pos hu')) hx'))
  refine ⟨X,hx.trans hU,Y,hX,hy',?_,hs.trans_lt (mul_lt_mul_of_pos_right ?_ (size_pos hX))⟩
  · have hh := Real.log_le_log (div_pos (size_pos hB) hc') hy
    rw [log_div (size_pos hB).ne' hc'.ne'] at hh
    have hn := Real.log_le_log hc' (show cost α r ≤ exp (a*m) from
      (by linarith : cost α r ≤ 2 * cost α r).trans hcost)
    rw [log_exp] at hn
    linarith only [hl,hh,hn,mul_le_mul_of_nonneg_right h₀ hm'.le]
  · have ht' : T^4 = exp (a*m) := by
      unfold T
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      _ ≤ (exp (a*m) * exp (a*m))^k := by
        rw [← mul_assoc,ht']
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hcost (exp_pos _).le) k
      _ < _ := by
        rw [← exp_add,← exp_nat_mul,exp_lt_exp]
        linarith only [mul_le_mul_of_nonneg_right h₁ hm'.le,mul_pos hε hm']

/-- If v + log P is strictly larger than the total-count rate, then
the heavy leaves have exponentially small energy against every large set. -/
theorem energy_decay {W : (t : ℕ) → Level P t → ℝ} {ν d : ℝ} {p e : ℕ}
    (hp : p.Prime) (he : P = p^e) (hη : 0 < η) (hg : 0 < ν + log P - d)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ C, TreeBounds P W (ν+ε) d C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      ∀ A B : Finset (Level P m), A.Nonempty → B.Nonempty →
      (∀ a ∈ A, exp ((ν-ε)*m) ≤ W m a) → 2*η*m ≤ log B.card →
      energy A B < exp (-δ*m) * A.card * B.card^2 := by
  obtain ⟨ε,hε,k,hk,h⟩ := expands hp he hη hg hw
  obtain ⟨δ,hδ,hl⟩ := slow_growth P hη hε hk
  refine ⟨ε,hε,δ,hδ,?_⟩
  filter_upwards [h,hl] with m hm h₀
  intro A B ha hb hh hB
  by_contra! h'
  obtain ⟨X,hx,Y,hX,hY,hy,hsmall⟩ := h₀ A B ha hb hB h'
  exact hsmall.not_ge (hm X Y hX hY (fun a h => hh a (hx h)) hy)

end EvenPowerDigits.Dim
