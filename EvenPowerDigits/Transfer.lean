module

public import EvenPowerDigits.Words
public import EvenPowerDigits.Counting

@[expose] public section


/-! Positive transfer on residue classes. The precision k of the representative
is free, provided that it suffices both for the word and for the weight. -/

namespace EvenPowerDigits

open Finset Filter

noncomputable def transfer (k : ℕ) (g : ℤ → ℝ) (u : ℤ) : ℝ :=
  ∑ a : Fin 5, if 2 ∣ u - a.val then g (parent k u a.val) else 0

theorem parent_spec {a u : ℤ} (k : ℕ) (hp : 2 ∣ u - a) :
    2^(k+2) ∣ 10 * parent k u a + a - u := by
  simpa [parent,hp] using (parent_exists k u a hp).choose_spec

theorem transfer_mono {g h : ℤ → ℝ} (hgh : ∀ u, g u ≤ h u) (k : ℕ) (u : ℤ) :
    transfer k g u ≤ transfer k h u := by
  apply sum_le_sum
  intro a _
  split
  · exact hgh _
  · exact le_rfl

theorem transfer_mul (k : ℕ) (g : ℤ → ℝ) (c : ℝ) (u : ℤ) :
    transfer k (fun v => g v * c) u = transfer k g u * c := by
  unfold transfer
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem transfer_f (j k : ℕ) (hj : j ≤ k) (u : ℤ) :
    (f (j+1) u : ℝ) = transfer k (fun v => (f j v : ℝ)) u := by
  unfold transfer f
  rw [wordSum, Int.cast_sum]
  apply sum_congr rfl
  intro a _
  by_cases hp : 2 ∣ u - (a.val:ℤ)
  · rw [if_pos hp]
    congr 2
    funext w
    exact strip j w _ _ _ ((pow_dvd_pow _ (show j+1 ≤ k+2 by omega)).trans (parent_spec k hp))
  · rw [if_neg hp, wordSum_eq]
    suffices h : (∑ w ∈ words j, hit (2^(j+1)) (10*(w:ℤ) + (a.val:ℤ) - u)) = 0 by
      exact_mod_cast h
    apply sum_eq_zero
    intro w _
    have hd : ¬ (2:ℤ)^(j+1) ∣ 10*(w:ℤ) + (a.val:ℤ) - u := by
      intro hd
      have := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd
      omega
    exact if_neg hd

/-- An upper certificate at fixed depth gives a bound for every length. -/
theorem f_upper {t : ℕ} {V : ℤ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hmin : ∀ u, 1 ≤ V u)
    (hstep : ∀ k ≥ t, ∀ u, transfer k V u ≤ r * V u) (j : ℕ) (u : ℤ) :
    (f j u : ℝ) ≤ V u * r^j := by
  induction j generalizing u with
  | zero => simpa [f, wordSum, hit] using hmin u
  | succ j ih =>
    rw [transfer_f j (j+t) (by omega)]
    refine (transfer_mono ih _ _).trans ?_
    rw [transfer_mul, pow_succ]
    exact (mul_le_mul_of_nonneg_right (hstep (j+t) (by omega) u)
      (pow_nonneg hr j)).trans_eq (by ring)

/-- Reversing the certificate inequality gives the lower bound used in the
normalization of the quadratic sums. -/
theorem f_lower {t : ℕ} {V : ℤ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hmax : ∀ u, V u ≤ 1)
    (hstep : ∀ k ≥ t, ∀ u, r * V u ≤ transfer k V u) (j : ℕ) (u : ℤ) :
    V u * r^j ≤ (f j u : ℝ) := by
  induction j generalizing u with
  | zero => simpa [f, wordSum, hit] using hmax u
  | succ j ih =>
    rw [transfer_f j (j+t) (by omega)]
    refine le_trans ?_ (transfer_mono ih _ _)
    rw [transfer_mul, pow_succ]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (hstep (j+t) (by omega) u) (pow_nonneg hr j))

theorem suffix_estimate {r C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (hf : ∀ j u, (f j u : ℝ) ≤ C * r^j) :
    UniformEstimate (fun l => range (l+1)) r := by
  refine ⟨C*r, by positivity, Eventually.of_forall fun l τ => ?_⟩
  have h := hf (l+1) (-τ)
  rw [f_eq_card, pow_succ] at h
  push_cast at h
  calc
    _ ≤ ((fiber (l+1) (-τ)).card : ℝ) := by exact_mod_cast tested_le_fiber l τ
    _ ≤ _ := h.trans_eq (by ring)

theorem counting_of_f_upper {r e C : ℝ} (hr : 0 < r) (hc : 0 < C)
    (hf : ∀ j u, (f j u : ℝ) ≤ C * r^j)
    (he : 0 < e) (hgap : r < (5:ℝ)^e) : CountingBound e :=
  counting_of_uniform (fun l => by rw [card_range]; omega)
    (suffix_estimate hr hc hf) hr he hgap

end EvenPowerDigits
