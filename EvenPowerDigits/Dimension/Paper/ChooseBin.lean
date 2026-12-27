module

public import EvenPowerDigits.Dimension.Paper.Negligible

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable {p M q : ℕ} [NeZero p] {B : Finset (Level p M)} {f : Level p M → ℝ}
    {δ : ℝ}

omit [NeZero p] in
theorem bin_cost (hp : 1 < (p:ℝ)) (q : ℕ) (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, ((bins p M + 1:ℕ):ℝ)^q * 2^q < (p:ℝ)^(δ*M) := by
  filter_upwards [absorb hp hδ q ((2*((p:ℝ)*2+1))^q),eventually_ge_atTop 1] with M hh hM
  rw [← mul_pow] at hh
  rw [← mul_pow]
  apply lt_of_le_of_lt _ hh
  refine pow_le_pow_left₀ (by positivity) ?_ q
  unfold bins
  push_cast
  linarith only [show (1:ℝ) ≤ M by exact_mod_cast hM]

theorem keep_piece (hp : 1 < (p:ℝ)) (hq : 2 ≤ q) (hδ' : δ < 1)
    (hM : 0 < M) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1)
    (hc : ((bins p M + 1:ℕ):ℝ)^q * 2^q < (p:ℝ)^(δ/2*M))
    (hl : (p:ℝ)^(-(δ/2)*M) * powerSum q f ≤ powerSum q (smooth B f)) :
    ∃ i < bins p M,
      (2:ℝ)^q * (p:ℝ)^(-δ*M) * powerSum q f ≤
        powerSum q (smooth B (restrict (bin f i) f)) := by
  have hp' := zero_lt_one.trans hp
  have hu (x) : f x ≤ 1 :=
    (single_le_sum (f := f) (fun _ _ => hf _) (mem_univ x)).trans_eq ht
  have hQ : 0 < powerSum q f := (rpow_pos_of_pos hp' _).trans_le (power_uniform hf ht hq)
  obtain ⟨i,hi,he⟩ := large_piece hq hf hu (bins p M) B
  have hh : (2:ℝ)^q * (p:ℝ)^(-δ*M) * powerSum q f ≤
      powerSum q (smooth B (piece f (bins p M) i)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((bins p M + 1:ℕ):ℝ)^q)
    rw [← mul_assoc,← mul_assoc]
    refine le_trans ?_ (hl.trans he)
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc.le
      (by positivity : 0 ≤ (p:ℝ)^(-δ*M))).trans_eq ?_) hQ.le
    rw [← rpow_add hp',show δ/2*M + -δ*M = -(δ/2)*M by ring]
  cases i with
  | zero =>
    have h₀ := hh.trans (tiny_relative hq hB hf ht)
    have h₁ := le_of_mul_le_mul_right h₀ hQ
    have h₂ : (p:ℝ)^(-δ*M) ≤ (p:ℝ)^(-(M:ℝ)) :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans h₁
    rw [rpow_le_rpow_left_iff hp] at h₂
    have hm : (0:ℝ) < M := by exact_mod_cast hM
    nlinarith
  | succ i =>
    exact ⟨i,Nat.succ_lt_succ_iff.mp (mem_range.mp hi),hh⟩

variable (S : System)

/-- Each loss is quantified for every fixed δ>0. The residue class, B and
the dyadic range may depend on δ and n. -/
theorem comparable (hq : 2 ≤ q) (hη : 0 < η S hq) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, let M := extraDepth S*n
      ∃ (B : Finset (Level S.p M)) (i : ℕ), let A := bin (tail S n M) i
        i < bins S.p M ∧ B.Nonempty ∧ A.Nonempty ∧
        (S.p:ℝ)^(gain S hq*M) ≤ B.card ∧
        (2:ℝ)^q * (S.p:ℝ)^(-δ*M) * S.moment q M ≤
          powerSum q (smooth B (restrict A (tail S n M))) ∧
        (S.p:ℝ)^(-δ*M) * S.moment q M ≤ edge (i+1)^q * A.card ∧
        (S.p:ℝ)^(-δ*M) * A.card * B.card^2 ≤ energy A B := by
  let d := min δ (1/2:ℝ)
  have hd : 0 < d := by unfold d;positivity
  have hd' : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd'' := half_pos hd
  filter_upwards [convolution_ball S hq hη hd'',
    (depth_mono (extra_pos S)).eventually (bin_cost S.prime_gt q hd''),
    (depth_mono (extra_pos S)).eventually (eventually_gt_atTop 0)] with n hb hc hm
  let M := extraDepth S*n
  obtain ⟨B,hB,hb',hl⟩ := hb
  have hf := tail_nonneg S n M
  have ht := tail_total S n M
  have he : powerSum q (tail S n M) = S.moment q M := tail_moment S n q M
  rw [← he] at hl
  obtain ⟨i,hi,hu⟩ := keep_piece S.prime_gt hq hd' hm hB hf ht hc hl
  have h₁ : (S.p:ℝ)^(-δ*M) ≤ (S.p:ℝ)^(-d*M) :=
    rpow_le_rpow_of_exponent_le S.prime_gt.le
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))
  have hQ : 0 < powerSum q (tail S n M) := he.symm ▸ S.moment_pos _ _
  have h₂ := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^q)) hQ.le).trans hu
  obtain ⟨hw,he'⟩ := bin_energy hq hB hf (edge_pos (i+1))
    (fun x hx => bin_mem.mp hx) (by positivity) h₂
  rw [he] at h₂ hw
  have hA := lt_of_lt_of_le (mul_pos (rpow_pos_of_pos (zero_lt_one.trans S.prime_gt) _)
    (S.moment_pos _ _)) hw
  exact ⟨B,i,hi,hB,card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right hA
    (pow_nonneg (edge_pos _).le _))),hb',h₂,hw,he'⟩

end
end EvenPowerDigits.Dim.Paper
