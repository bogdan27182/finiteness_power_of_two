module

public import EvenPowerDigits.Characters

@[expose] public section


/-! Finite Fourier inversion on consecutive frequencies, with arbitrary
integer starting point. We leave the factor N on the left. -/

namespace EvenPowerDigits

open Finset

noncomputable def dirichlet (N : ℕ) (x : ℝ) : ℂ :=
  ∑ t ∈ range N, e (x*t)

theorem dirichlet_le (N : ℕ) (x : ℝ) : ‖dirichlet N x‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem dirichlet_geom (N : ℕ) (x : ℝ) :
    ‖dirichlet N x‖ * ‖e x - 1‖ ≤ 2 := by
  unfold dirichlet
  simp_rw [e_nat]
  rw [← norm_mul, geom_sum_mul, ← e_nat]
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem orthogonal {N : ℕ} (hN : 0 < N) (d : ℤ) :
    dirichlet N (d / (N:ℝ)) = if (N:ℤ) ∣ d then (N:ℂ) else 0 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  unfold dirichlet
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    push_cast
    rw [mul_div_cancel_left₀ _ hn]
    simp [e_nat]
  · rename_i h
    have he : e (d / (N:ℝ)) ≠ 1 := by
      intro he
      obtain ⟨k,hk⟩ := e_eq_one.mp he
      apply h
      refine ⟨k,?_⟩
      rw [div_eq_iff hn, mul_comm] at hk
      exact_mod_cast hk
    simp_rw [e_nat]
    rw [geom_sum_eq he, ← e_nat, div_mul_cancel₀ _ hn, e_int, sub_self, zero_div]

theorem orthogonal_shift {N t u : ℕ} (ht : t < N) (hu : u < N) (b : ℤ) :
    ∑ j ∈ range N, e ((((b+j : ℤ) : ℝ)) * ((t:ℝ)-u) / N) =
      if t = u then (N:ℂ) else 0 := by
  have he : ∀ j : ℕ, e (((b+j : ℤ) : ℝ) * ((t:ℝ)-u) / N) =
      e ((b:ℝ)*(t-u)/N) * e ((((t:ℤ)-u : ℤ) : ℝ) / N * j) := by
    intro j
    rw [← e_add]
    push_cast
    ring_nf
  simp_rw [he, ← mul_sum]
  rw [← dirichlet, orthogonal (by omega)]
  by_cases hh : t = u
  · subst u; simp
  · have hd : ¬ (N:ℤ) ∣ (t:ℤ)-u :=
      fun h => hh ((Nat.modEq_of_dvd h).eq_of_lt_of_lt hu ht).symm
    rw [if_neg hd, if_neg hh, mul_zero]

theorem invert_partial {N t T : ℕ} (ht : t < N) (hT : T ≤ N) (β : ℝ) (b : ℤ) :
    (N:ℂ) * (if t < T then e (β*t) else 0) =
      ∑ j ∈ range N, dirichlet T (β - ((b+j : ℤ) : ℝ) / N) *
        e (((b+j : ℤ) : ℝ) * t / N) := by
  unfold dirichlet
  simp_rw [sum_mul]
  rw [sum_comm]
  have he (j u : ℕ) :
      e ((β - ((b+j : ℤ) : ℝ) / N) * u) * e (((b+j : ℤ) : ℝ) * t / N) =
      e (β*u) * e (((b+j : ℤ) : ℝ) * ((t:ℝ)-u) / N) := by
    rw [← e_add, ← e_add]
    ring_nf
  simp_rw [he, ← mul_sum]
  symm
  have hoff (u) (hu : u ∈ range T) (hne : u ≠ t) :
      e (β*u) * ∑ j ∈ range N, e (((b+j : ℤ) : ℝ) * ((t:ℝ)-u) / N) = 0 := by
    rw [orthogonal_shift ht ((mem_range.mp hu).trans_le hT),if_neg hne.symm,mul_zero]
  split
  · rename_i h
    rw [sum_eq_single_of_mem t (mem_range.mpr h) hoff,orthogonal_shift ht ht,if_pos rfl,mul_comm]
  · rename_i h
    rw [mul_zero]
    exact sum_eq_zero fun u hu => hoff u hu (by have := mem_range.mp hu; omega)

theorem invert {N t : ℕ} (ht : t < N) (β : ℝ) (b : ℤ) :
    (N:ℂ) * e (β*t) =
      ∑ j ∈ range N, dirichlet N (β - ((b+j : ℤ) : ℝ) / N) *
        e (((b+j : ℤ) : ℝ) * t / N) := by
  simpa only [if_pos ht] using invert_partial ht le_rfl β b

end EvenPowerDigits
