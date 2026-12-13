import EvenPowerDigits.Norm.Suprema

namespace EvenPowerDigits.Norms

open Finset Moment

/-- Supremum over all real shifts of the fourth norm of H. -/
noncomputable def H₄ (k : ℕ) := E 0 k 1 0 0

theorem H₄_pos (k : ℕ) : 0 < H₄ k := E_pos (by decide) _ _ _

theorem fourth_norm {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    ∑ y ∈ range (5^k), H k y t ^ 4 ≤ H₄ k ^ 4 := by
  have hh : cell 1 0 t := by simpa [cell] using ht
  simpa [fourth,liftAt,H₄] using fourth_le_E hh 0 k 0

theorem H₄_le {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ y ∈ range (5^k), H k y t ^ 4 ≤ C^4) :
    H₄ k ≤ C := by
  refine E_le (by decide) hc (fun t ht => ?_)
  simpa [fourth,liftAt] using h t (by simpa [cell] using ht)

theorem family_coset {K k : ℕ} (n : ℕ) (S : Finset ℕ) (a : ℕ → ℤ) (b : ℤ)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : Repetitions K (n+k) S a) (ha : ∀ x ∈ S, a x ≡ b [ZMOD 5^n]) :
    ∑ x ∈ S, H (n+k) (a x) t ^ 4 ≤ (K * H₄ k ^ 4) * H n b t ^ 4 := by
  induction n generalizing a b t with
  | zero =>
    have hh : ∀ x ∈ S, a x ≡ (0:ℤ) [ZMOD 5^0] := by simp [Int.ModEq]
    have hc : cell 1 0 t := by simpa [cell] using ht
    simpa [H₄] using (reindex hm hh t).trans
      (mul_le_mul_of_nonneg_left (fourth_le_E hc 0 k 0) (by positivity))
  | succ n ih =>
    rw [Nat.succ_add] at hm ⊢
    let z := b%5
    have hz : b ≡ z [ZMOD 5] := (Int.mod_modEq _ _).symm
    have hz' : b ≡ z+5 [ZMOD 5] := by simp [z,Int.ModEq]
    have haux {u : ℤ} (hu : b ≡ u [ZMOD 5]) :
        ∀ x ∈ S, a x ≡ u [ZMOD 5] :=
      fun x hx => ((ha x hx).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero n))).trans hu
    obtain ⟨L,hL⟩ := children (haux hz) (n+k)
    obtain ⟨R,hR⟩ := children (haux hz') (n+k)
    obtain ⟨l,hl⟩ := child_exists hz n
    obtain ⟨r,hr⟩ := child_exists hz' n
    have hlo : 0 ≤ z := by unfold z; omega
    have hhi : z < 5 := by unfold z; omega
    have h₀ := ih L l _ (translate_mem (z := z) hlo (by omega) ht)
      (hm.child hL) (hL.residue (by omega) ha hl)
    have h₁ := ih R r _ (translate_mem (z := z+5) (by omega) (by omega) ht)
      (hm.child hR) (hR.residue (by omega) ha hr)
    rw [H_step t hlo hhi hl hr]
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (fourth_sum (H_pos _ _ _) (H_pos _ _ _) h₀ h₁ (abs_nonneg _) (abs_nonneg _))
    rw [H_step t hlo hhi (hL x hx) (hR x hx)]

theorem coset_fourth (n k : ℕ) (r : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    fourth n k r t ^ ((4:ℝ)⁻¹) ≤ H n r t * H₄ k := by
  have h := family_coset n _ _ r t ht (no_repetition n k r)
    (fun x _ => lift_congr n r x)
  have he : fourth n k r t ≤ (H n r t * H₄ k)^4 := by
    rw [mul_pow,mul_comm]
    simpa [fourth] using h
  have hp := mul_pos (H_pos n r t) (H₄_pos k)
  have h' := Real.rpow_le_rpow (fourth_pos _ _ _ _).le he (by norm_num : (0:ℝ) ≤ 4⁻¹)
  rwa [← Real.rpow_natCast_mul hp.le,Nat.cast_ofNat,mul_inv_cancel₀ (by norm_num),Real.rpow_one] at h'

end EvenPowerDigits.Norms
