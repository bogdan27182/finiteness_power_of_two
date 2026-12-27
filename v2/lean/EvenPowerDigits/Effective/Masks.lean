import EvenPowerDigits.Counting

namespace EvenPowerDigits.Effective

noncomputable section

open Finset Real
open scoped Pointwise Classical

theorem mask_spec {S T : Finset ℕ} {K : ℕ} (ht : T ∈ masks S K) : T ⊆ S ∧ T.card ≤ K := by
  induction K generalizing T with
  | zero =>
    simp only [masks,mem_singleton] at ht
    simp [ht]
  | succ k ih =>
    rw [masks,mem_union] at ht
    rcases ht with ht|ht
    · exact ⟨(ih ht).1,(ih ht).2.trans (Nat.le_succ _)⟩
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    obtain ⟨U,hu,rfl⟩ := mem_image.mp h
    exact ⟨insert_subset hi (ih hu).1,(card_insert_le _ _).trans (Nat.succ_le_succ (ih hu).2)⟩

theorem exp_two : exp 2 ≤ 8 := by
  have he : (0.98:ℝ) ≤ exp (-0.02) := by
    exact (by norm_num : (0.98:ℝ) ≤ -0.02 + 1).trans (add_one_le_exp _)
  have hh := pow_le_pow_left₀ (by norm_num) he 100
  rw [← exp_nat_mul,show ((100:ℕ):ℝ)* -0.02 = -2 by norm_num,exp_neg] at hh
  exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 8) (exp_pos _)).mp
    ((by norm_num : (8:ℝ)⁻¹ ≤ 0.98^100).trans hh)

/-- Reweight each subset by L^(-|T|) before summing. The resulting constant
is independent of K, even when both digit blocks are tested. -/
theorem mask_count {S : Finset ℕ} {L : ℝ} (hL : 1 ≤ L) (hs : (S.card:ℝ) ≤ 2*L) (K : ℕ) :
    ((masks S K).card:ℝ) ≤ 8 * L^K := by
  have hL' := zero_lt_one.trans_le hL
  have ht : masks S K ⊆ S.powerset := fun _ h => mem_powerset.mpr (mask_spec h).1
  have hh : ∑ T ∈ S.powerset, (L⁻¹:ℝ)^T.card ≤ 8 := by
    have he := prod_add_one (f := fun _ => L⁻¹) S
    simp only [prod_const] at he
    rw [← he]
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
    rw [← exp_nat_mul]
    exact (exp_le_exp.mpr (by rw [← div_eq_mul_inv,div_le_iff₀ hL']; exact hs)).trans exp_two
  rw [← div_le_iff₀ (by positivity),div_eq_mul_inv,← inv_pow,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun T : Finset ℕ => L⁻¹^T.card)
    (fun T h => pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL) (mask_spec h).2)) ?_
  exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans hh

theorem shifted_count {S : Finset ℕ} {l : ℕ} {B : ℝ}
    (hu : ∀ τ : ℤ, ((tested l S τ).card:ℝ) ≤ B) (K : ℕ) :
    ((good K l).card:ℝ) ≤ ((masks S K).card:ℝ) * B := by
  have h := (card_le_card (good_subset K l S)).trans card_biUnion_le
  calc
    _ ≤ ∑ T ∈ masks S K, ((tested l S (shift T)).card:ℝ) := by exact_mod_cast h
    _ ≤ ∑ _T ∈ masks S K, B := sum_le_sum (fun _ _ => hu _)
    _ = _ := by simp

end
end EvenPowerDigits.Effective
