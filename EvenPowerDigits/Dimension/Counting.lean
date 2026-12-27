module

public import Mathlib.Tactic

@[expose] public section


/-! Elementary counting inequalities for the finite groups in Section 5. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {ι κ : Type*}

theorem size_pos {s : Finset ι} (hs : s.Nonempty) : 0 < (s.card : ℝ) :=
  by exact_mod_cast card_pos.mpr hs

theorem fiber_bound [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (g : ι → κ) {c : ℝ}
    (h : ∀ b ∈ t, c ≤ ((s.filter fun a => g a = b).card : ℝ)) :
    t.card * c ≤ s.card := by
  calc
    _ = ∑ _b ∈ t, c := by simp
    _ ≤ ∑ b ∈ t, ∑ _a ∈ s with g _a = b, (1:ℝ) :=
      sum_le_sum fun b hb => by simpa using h b hb
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      simpa using (show (((s.filter fun a => g a ∈ t).card):ℝ) ≤ s.card by
        exact_mod_cast card_filter_le _ _)

theorem indicator_sum (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ((s.filter P).card:ℝ) = ∑ x ∈ s, if P x then 1 else 0 := (sum_boole P s).symm

theorem swap_counts (s : Finset ι) (t : Finset κ) (P : ι → κ → Prop)
    [∀ x y, Decidable (P x y)] :
    (∑ x ∈ s, ((t.filter fun y => P x y).card : ℝ)) =
    ∑ y ∈ t, ((s.filter fun x => P x y).card : ℝ) := by
  simp_rw [indicator_sum]
  rw [sum_comm]

theorem finite_cs (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f

theorem subset_sum_le {s t : Finset ι} (h : s ⊆ t) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hf i

/-- Count elements above a threshold by bounding the contributions from
the two sides separately. -/
theorem popular {s : Finset ι} (f : ι → ℝ) {a B : ℝ} (hb : 0 < B)
    (hmax : ∀ x ∈ s, f x ≤ B)
    (h : 2 * a * B * s.card ≤ ∑ x ∈ s, f x) :
    a * s.card ≤ ((s.filter fun x => a * B ≤ f x).card:ℝ) := by
  let T := s.filter fun x => a * B ≤ f x
  by_cases ha : a ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (by positivity)).trans (by positivity)
  have he (x) (hx : x ∈ s) : f x ≤ (if a * B ≤ f x then B else 0) + a * B := by
    split
    · exact le_add_of_le_of_nonneg (hmax x hx) (by have := not_le.mp ha; positivity)
    · linarith
  have hh := h.trans (sum_le_sum he)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hb
  linarith only [hh]

theorem retain_half {s : Finset ι} (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) (h : 8 * ∑ x ∈ s, f x ≤ (s.card:ℝ)^2) :
    (s.card:ℝ)/2 ≤ ((s.filter fun x => f x ≤ s.card/4).card:ℝ) := by
  rcases s.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  have hs := size_pos h₀
  let T := s.filter fun x => ¬f x ≤ (s.card:ℝ)/4
  have he : T.card * ((s.card:ℝ)/4) ≤ ∑ x ∈ s, f x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
      (subset_sum_le (filter_subset _ _) hf)
  have hc : ((s.filter fun x => f x ≤ (s.card:ℝ)/4).card:ℝ) + T.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) (fun x => f x ≤ (s.card:ℝ)/4)
  have ht : (T.card:ℝ) ≤ s.card/2 := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [h,he]
  linarith

end EvenPowerDigits.Dim
