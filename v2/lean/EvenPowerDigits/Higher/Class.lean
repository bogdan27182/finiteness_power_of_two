import EvenPowerDigits.Higher.Progression
import EvenPowerDigits.Normalized

/-! Completing a possibly truncated upper-digit sum. -/

namespace EvenPowerDigits.Higher

open Finset Lift

variable {s w m T v b : ℕ} {τ U : ℤ}

noncomputable def phaseAt (b : ℕ) (F : ℤ) (n : ℕ) :=
  e ((F:ℝ) * ((2:ℝ)^n / 10^b))

theorem choose_frequency (w v q : ℕ) (A : ℤ) :
    ∃ B : ℕ, B < 5^w ∧ ∀ b : ℤ, ‖Wsum w v A b q‖ ≤ ‖Wsum w v A B q‖ := by
  obtain ⟨B,hB,h⟩ := exists_max_image (range (5^w)) (fun B => ‖Wsum w v A B q‖)
    (nonempty_range_iff.mpr (by positivity))
  refine ⟨B,mem_range.mp hB,fun b => ?_⟩
  let a := (b%5^w).toNat
  have ha : a < 5^w := (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (by
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity))
  have he : (a:ℤ) ≡ b [ZMOD 5^w] := by
    unfold a
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.mod_modEq _ _
  refine le_trans (le_of_eq ?_) (h a (mem_range.mpr ha))
  unfold Wsum
  congr 1
  exact sum_congr rfl fun y _ => by rw [chi_congr (he.mul_right y)]

/-- Lemma 4.2 with F written as 5^v U and b' = 2s+b. The chosen frequency
B realizes the upper bound. T may be any length at most Q. -/
theorem Affine.complete (A : Affine s w m τ) (hw : 1 ≤ w) (hws : w ≤ s)
    (hm : 2*s+w ≤ m) (hT : T ≤ 5^w) (hb : b ≤ w) (hv : v < b) (hU : ¬5 ∣ U) :
    ∃ (A' : ℤ) (B : ℕ), ¬5 ∣ A' ∧ B < 5^w ∧
      ‖∑ n ∈ segment s w m T τ, phaseAt (2*s+b) (5^v*U) n‖ ≤
        81*w * ‖Wsum w A.v A' B (b-v)‖ := by
  obtain ⟨H,hH,hp⟩ := period_unit (show 0 < s by omega)
  obtain ⟨L,hL,hc⟩ := inverse A.hc w hw
  obtain ⟨z,β,K,hz,hK,hφ⟩ :=
    phase (hb.trans hws) hv (by omega : 2*s+b ≤ m) hH hU hp
  obtain ⟨B,hB,hmax⟩ := choose_frequency w A.v (b-v) (K*L^2)
  refine ⟨K*L^2,B,unit_mul hK (unit_pow hL 2),hB,?_⟩
  let t := param w L A.d
  let f := fun y => chi (b-v) (K*(t y:ℤ)^2)
  have he : ∑ n ∈ segment s w m T τ, phaseAt (2*s+b) (5^v*U) n =
      z * ∑ y ∈ Y w A.v, (if t y < T then e (β*t y) else 0)*f y := by
    rw [A.reindex hc hT,mul_sum]
    apply sum_congr rfl
    intro y _
    unfold t f phaseAt
    rw [hφ]
    split <;> simp [t]
  rw [he,norm_mul,hz,one_mul]
  apply completion_partial hw β hT (Y w A.v) t (param_lt _ _ _) f (norm_nonneg _)
  intro a
  obtain ⟨b',he'⟩ := completed_on (w := w) (q := b-v) (by omega) (Y w A.v) A.d L K a
  exact he'.le.trans (hmax b')

noncomputable def errorRate (w : ℕ) : ℝ := w * (5:ℝ)^(-(0.01440:ℝ)*w)

theorem errorRate_pos (hw : 1 ≤ w) : 0 < errorRate w := by unfold errorRate; positivity

/-- Error relative to the number that pass in a complete period. -/
theorem segment_bound_of (hbound : QuadraticAt 1.001 gain) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s w m T v b : ℕ} {τ U : ℤ},
      1 ≤ w → w ≤ s → 2*s+w ≤ m → T ≤ 5^w → b ≤ w → v < b → w ≤ 3*(b-v) →
      ¬5 ∣ U → Low s m τ →
      ‖∑ n ∈ segment s w m T τ, phaseAt (2*s+b) (5^v*U) n‖ ≤
        C * errorRate w * (segment s w m (5^w) τ).card := by
  obtain ⟨C,hC,h⟩ := normalized_quadratic_of hbound
  refine ⟨81*C,by positivity,?_⟩
  intro s w m T v b τ U hw hws hm hT hb hv hq hU hlo
  obtain ⟨A⟩ := affine_exists hw hws (by omega : s+w ≤ m) hlo
  obtain ⟨K,B,hK,_,hk⟩ := A.complete hw hws hm hT hb hv hU
  have he := (h w A.v A.hv K B hK (b-v) (by omega) (by omega)).1 hq
  have hf : 0 < (f w A.v:ℝ) := lt_of_lt_of_le (by positivity) (word_bounds w A.v).1
  have he' := (div_le_iff₀ hf).mp he
  rw [← A.card hw,Int.cast_natCast] at he'
  exact hk.trans ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq (by
    unfold errorRate
    ring))

theorem segment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {s w m T v b : ℕ} {τ U : ℤ},
      1 ≤ w → w ≤ s → 2*s+w ≤ m → T ≤ 5^w → b ≤ w → v < b → w ≤ 3*(b-v) →
      ¬5 ∣ U → Low s m τ →
      ‖∑ n ∈ segment s w m T τ, phaseAt (2*s+b) (5^v*U) n‖ ≤
        C * errorRate w * (segment s w m (5^w) τ).card :=
  segment_bound_of sharp_quadratic

end EvenPowerDigits.Higher
