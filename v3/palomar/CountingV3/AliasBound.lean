module

public import CountingV3.AliasMass

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted
variable {s k w j t M n : ℕ} {D E : ℝ} {U : R5 k → ℝ} {R : R5 k → R5 s}
  {A : Fin n → Alphabet} {b : Fin n → ℝ}

theorem charge_le (hu : ∀ d, 0 ≤ U d) (ht : t ≤ s)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ z, source w t U R z ≤ ∑ i, b i * distribution (A i) t z)
    (x : ℝ) (a : R5 s) :
    charged w U R x a ≤ 3^(s-t) * ∑ i, b i * blockSum (A i) t x a.val := by
  rw [charged]
  split
  · rename_i ha
    refine le_trans (b := ∑ d ∈ residues k w,
      U d * (3^(s-t) * phi t x ((a.val:R5 t)*((R d).val:R5 t)))) ?_ ?_
    · refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hu _)
      have hh := congrArg (ZMod.castHom (pow_dvd_pow 5 ht) (R5 t)) (ZMod.natCast_zmod_val (a*R d))
      rw [map_natCast,map_mul,ZMod.castHom_apply,ZMod.castHom_apply] at hh
      simp only [← ZMod.natCast_val] at hh
      simpa only [hh] using cut_phi ht x (a*R d)
    simp_rw [mul_left_comm (U _) ((3:ℝ)^(s-t)),← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_fiberwise_of_maps_to
      (s := residues k w) (t := univ) (g := fun d => ((R d).val:R5 t)) (fun _ _ => mem_univ _)]
    simp_rw [← fun i => block_eq (A i) t x a ha, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_le_sum fun z _ => ?_
    simp_rw [← mul_assoc,← sum_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h z) (pos ..))
    rw [source,sum_mul]
    exact sum_le_sum fun d hd => by rw [(mem_filter.mp hd).2]
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (hb i) (block_nn ..))

theorem charge_N (hu : ∀ d, 0 ≤ U d) (ht : t ≤ s) (hm : s < t+M)
    (hb : ∀ i, 0 ≤ b i) (hE : 1 ≤ E) (hw : ∑ i, b i ≤ D*1.81^w)
    (h : ∀ z, source w t U R z ≤ ∑ i, b i * distribution (A i) t z)
    (hA : ∀ i, ∀ x, N 4.15 ((A i).Y univ t x) ≤ E*4.7163^t) (x : ℝ) :
    N 4.15 (charged w U R x) ≤ 3^M*(E*4.7163^s * (D*1.81^w)) := by
  let f (i) (a : R5 s) := blockSum (A i) t x a.val
  have hh (i) (a) : 0 ≤ f i a := block_nn ..
  have hg (i) (_ : i ∈ univ) : N 4.15 (f i) ≤ E*4.7163^t := by
    unfold f
    rw [N_down ht _ (blockSum (A i) t x)]
    unfold blockSum
    by_cases h₀ : t = 0
    · simp only [if_true,h₀,pow_zero,mul_one]
      rw [N_const (by norm_num) _ zero_le_one]
      exact hE
    simp only [if_neg h₀]
    exact hA i x
  refine (N_mono (by norm_num : (0:ℝ) < 4.15) (charged_nn hu R w x)
    (charge_le hu ht hb h x)).trans ?_
  rw [N_mul (by norm_num) (by positivity) (fun a => sum_nonneg fun i _ => mul_nonneg (hb i) (hh i a))]
  refine (mul_le_mul_of_nonneg_left (pieces (by norm_num : (1:ℝ) ≤ 4.15) univ b hb f hh hg)
    (by positivity)).trans ?_
  have h₀ : 0 ≤ ∑ i, b i := sum_nonneg fun _ _ => hb _
  have hx : s-t ≤ M := by omega
  gcongr <;> norm_num

end
end CountingV3.Projected
