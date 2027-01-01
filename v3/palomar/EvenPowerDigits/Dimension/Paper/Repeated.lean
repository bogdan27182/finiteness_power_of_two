module

public import EvenPowerDigits.Dimension.Paper.Cost
public import EvenPowerDigits.Dimension.Paper.ChooseBin

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable {p M k r q : ℕ} [NeZero p] {δ ε a : ℝ} {A B : Finset (Level p M)}

/-- Balog–Szemerédi–Gowers with L=p^M and the actual energy fraction,
followed by the retained-subset Plünnecke lemma. -/
theorem repeated (hp : 1 < (p:ℝ)) (hr : 1 ≤ r) (hk : 4*(k:ℝ)/r < ε)
    (ha : a*k ≤ ε/2) (ha' : a ≤ ε)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (he : (p:ℝ)^(-δ*M) * A.card * B.card^2 ≤ energy A B)
    (hc : ∀ b : ℝ, (p:ℝ)^(-δ*M) ≤ b → b ≤ 1 → 2 * cost b r ≤ (p:ℝ)^(a*M)) :
    ∃ X ⊆ A, ∃ H : Finset (Level p M), X.Nonempty ∧ H.Nonempty ∧
      (A.card:ℝ) ≤ (p:ℝ)^(ε*M) * X.card ∧
      (B.card:ℝ) ≤ (p:ℝ)^(ε*M) * H.card ∧
      ((X+k • H).card:ℝ) ≤ (p:ℝ)^(3*ε*M/2) * X.card := by
  let b := fraction A B
  let T := (p:ℝ)^((M:ℝ)/r)
  have hu := fraction_upper A B
  have hp' := zero_lt_one.trans hp
  have hA' := size_pos hA
  have hB' := size_pos hB
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have hb : (p:ℝ)^(-δ*M) ≤ b := (le_div_iff₀ (by positivity)).mpr (by rwa [← mul_assoc])
  have hb' := (rpow_pos_of_pos hp' _).trans_le hb
  have hC : 0 < cost b r := zero_lt_one.trans_le (cost_ge hb' hu _)
  have ht : 1 ≤ T := one_le_rpow hp.le (by positivity)
  have ht' : (A.card:ℝ) ≤ T^r * B.card := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ B.card from card_pos.mpr hB)))
    unfold T
    rw [← rpow_mul_natCast hp'.le,div_mul_cancel₀ _ hr'.ne',rpow_natCast]
    exact_mod_cast (card_le_univ A).trans_eq (ZMod.card (p^M))
  obtain ⟨U,hu',H,hU,hH,hadd⟩ :=
    small_sumsets hA hB hb' hu (fraction_eq hA hB).le ht ht'
  have hn : U.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos hA' hC).trans_le hU))
  have hn' : H.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos hB' hC).trans_le hH))
  obtain ⟨X,hx,hX,hsum⟩ := plunnecke hn (by unfold T;positivity) hadd k
  have ht'' : 2*cost b r ≤ (p:ℝ)^(ε*M) := (hc b hb hu).trans
    (rpow_le_rpow_of_exponent_le hp.le (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _)))
  refine ⟨X,hx.trans hu',H,card_pos.mp (Nat.cast_pos.mp
    ((half_pos (size_pos hn)).trans hX)),hn',?_,?_,?_⟩
  · have hh := (div_le_iff₀' hC).mp hU
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht'' (Nat.cast_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_left hX.le hC.le]
  · exact ((div_le_iff₀' hC).mp hH).trans (mul_le_mul_of_nonneg_right
      ((by linarith only [hC] : cost b r ≤ 2*cost b r).trans ht'') (Nat.cast_nonneg _))
  exact hsum.trans (mul_le_mul_of_nonneg_right (power_rate hp hr hk ha hb' (hc b hb hu))
    (Nat.cast_nonneg _))

variable (S : System)

/-- The upper sumset estimate with all exponential costs paid, before
the two applications of tree regularization. -/
theorem small_repeated (hq : 2 ≤ q) (hη : 0 < η S hq) (hε : 0 < ε) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, let M := extraDepth S*n
      ∃ (A H : Finset (Level S.p M)) (α : ℝ), 0 < α ∧ A.Nonempty ∧ H.Nonempty ∧
        (∀ x ∈ A, α < tail S n M x ∧ tail S n M x ≤ 2*α) ∧
        (S.p:ℝ)^((gain S hq-ε)*M) ≤ H.card ∧
        (S.p:ℝ)^(-(2*ε)*M) * S.moment q M ≤ α^q * A.card ∧
        ((A+k • H).card:ℝ) ≤ (S.p:ℝ)^(3*ε*M/2) * A.card := by
  obtain ⟨r,hr,hk'⟩ := choose_r hk hε
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₂ := zero_lt_one.trans_le hk₁
  let a := (ε/2)/k
  have ha : 0 < a := by unfold a;positivity
  have ha' : a*k = ε/2 := div_mul_cancel₀ _ hk₂.ne'
  have ha'' : a ≤ ε :=
    (le_mul_of_one_le_right ha.le hk₁).trans (ha'.le.trans (half_le_self hε.le))
  obtain ⟨δ,hδ,hd,hc⟩ := fixed_cost S.prime_gt ha hr
  filter_upwards [comparable S hq hη hδ,(depth_mono (extra_pos S)).eventually hc] with n hh hcost
  let M := extraDepth S*n
  obtain ⟨B,i,_,hB,hA,hb,_,hl,he⟩ := hh
  obtain ⟨X,hx,H,hX,hH,hc',hH',hu⟩ := repeated S.prime_gt hr hk' ha'.le ha'' hA hB he hcost
  refine ⟨X,H,edge (i+1),edge_pos _,hX,hH,fun x h => bin_mem.mp (hx h),?_,?_,hu⟩
  · have hp := zero_lt_one.trans S.prime_gt
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (ε*M))
    rw [← rpow_add hp,show ε*M+(gain S hq-ε)*M = gain S hq*M by ring]
    exact hb.trans hH'
  have hp := zero_lt_one.trans S.prime_gt
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (ε*M))
  rw [← mul_assoc,← rpow_add hp,show ε*M + -(2*ε)*M = -ε*M by ring]
  have hw : (S.p:ℝ)^(-ε*M) ≤ (S.p:ℝ)^(-δ*M) :=
    rpow_le_rpow_of_exponent_le S.prime_gt.le
      (mul_le_mul_of_nonneg_right (neg_le_neg (hd.trans ha'')) (Nat.cast_nonneg _))
  have h₁ := (mul_le_mul_of_nonneg_right hw (S.moment_pos q M).le).trans hl
  have h₂ := mul_le_mul_of_nonneg_left hc' (pow_nonneg (edge_pos (i+1)).le q)
  exact (h₁.trans h₂).trans_eq (by ring)

end
end EvenPowerDigits.Dim.Paper
