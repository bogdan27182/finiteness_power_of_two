import EvenPowerDigits
import EvenPowerDigits.FourierTransfer

/-! The two norm estimates for H and the quadratic bound with Λ = 1.001. -/

namespace EvenPowerDigits

open Finset

theorem residues_mult (j : ℕ) : Multiplicity j (range (5^j)) (fun x => x) := by
  intro c
  apply le_trans (b := 1) _ (by decide)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have he : x ≡ y [MOD 5^j] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact hx'.trans hy'.symm
  exact he.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)

/-- Lemma 3.2. The fourth norm is stated after raising to the fourth power. -/
theorem transfer_estimates :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ j t, t ∈ Set.Icc (0:ℝ) 1 →
      (∀ a, H j a t ≤ C * 1.001^j ∧ H j a t ≤ (6/5)^j) ∧
      ∑ a ∈ range (5^j), H j a t ^ 4 ≤ D * 1.41^j := by
  obtain ⟨C,hC,h⟩ := Moment.H_sup Moment.Sup.witness
  obtain ⟨D,hD,hh⟩ := Moment.H_fourth fullWitness
  exact ⟨C,D,hC,hD,fun j t ht => ⟨fun a => ⟨h j a t ht,H_elementary _ _ _⟩,
    hh _ _ _ t ht (residues_mult j)⟩⟩

/-- Fourth-power form of the coset estimate. M is any uniform bound on the
fourth powers of the norms at length k. -/
theorem H_coset {k : ℕ} {M : ℝ}
    (h : ∀ (S : Finset ℕ) (a : ℕ → ℤ) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      Multiplicity k S a → ∑ x ∈ S, H k (a x) t ^ 4 ≤ M)
    (n : ℕ) (S : Finset ℕ) (a : ℕ → ℤ) (b : ℤ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hm : Multiplicity (n+k) S a) (ha : ∀ x ∈ S, a x ≡ b [ZMOD 5^n]) :
    ∑ x ∈ S, H (n+k) (a x) t ^ 4 ≤ M * H n b t ^ 4 := by
  induction n generalizing a b t with
  | zero => simpa using h S a t ht (by simpa using hm)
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
      (hL.multiplicity hm) (hL.residue (by omega) ha hl)
    have h₁ := ih R r _ (translate_mem (z := z+5) (by omega) (by omega) ht)
      (hR.multiplicity hm) (hR.residue (by omega) ha hr)
    rw [H_step t hlo hhi hl hr]
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (fourth_sum (H_pos _ _ _) (H_pos _ _ _) h₀ h₁ (abs_nonneg _) (abs_nonneg _))
    rw [H_step t hlo hhi (hL x hx) (hR x hx)]

theorem sharp_coset : CosetAt 1.001 1.41 := by
  obtain ⟨C,hC,h⟩ := Moment.H_sup Moment.Sup.witness
  obtain ⟨D,hD,hh⟩ := Moment.H_fourth fullWitness
  refine ⟨D * C^4,by positivity,?_⟩
  intro n k S a U b hm ha
  have ht : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  calc
    _ ≤ ∑ x ∈ S, ((5/2)^(n+k) * H (n+k) (a x) 0)^4 := by
      exact sum_le_sum fun x _ => pow_le_pow_left₀ (linear_nonneg _ _ _ _)
        (linear_le_H _ _ _ _) _
    _ = ((5/2)^(n+k))^4 * ∑ x ∈ S, H (n+k) (a x) 0 ^ 4 := by
      simp only [mul_pow,mul_sum]
    _ ≤ ((5/2)^(n+k))^4 * (D * 1.41^k * (C * 1.001^n)^4) :=
      mul_le_mul_of_nonneg_left ((H_coset (hh k) n S a b 0 ht hm ha).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H_pos _ _ _).le (h n b 0 ht) 4)
          (by positivity))) (by positivity)
    _ = _ := by ring

noncomputable def gain : ℝ := ((1.41 / 2.500012) ^ (1/4:ℝ))

theorem sharp_quadratic : QuadraticAt 1.001 gain :=
  quadratic_at_of_fourth (by norm_num) (by norm_num)
    (fun j u => (word_bounds j u).2) sharp_coset

/-- Theorem 3.1 in the quotient variable of the manuscript. -/
theorem uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      ‖Wsum w v A B q‖ ≤ C * 2.500012^w * 1.001^(w-q) * gain^(q/2) :=
  Wsum_bound_at sharp_quadratic

end EvenPowerDigits
