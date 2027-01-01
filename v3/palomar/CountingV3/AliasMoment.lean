module

public import CountingV3.AliasBound

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted
variable {s k w j M : ℕ} {D E : ℝ} {U : R5 k → ℝ} {R : R5 k → R5 s}

theorem sigma_peel (h : k = w+s) (hr : ∀ d ∈ residues k w,
    (2:R5 k)^j*d = 10^w*(↑(R d).val:R5 k)) :
    sigma s j w U = fun a => ∑ n ∈ range (2^w), weight w s n 0 *
      charged w U R (branch w s n 0) a := by
  funext a
  by_cases ha : ¬5 ∣ a.val
  · simp only [sigma,charged,if_pos ha,mul_sum]
    rw [sum_comm (s := range (2^w))]
    refine sum_congr rfl fun d hd => ?_
    rw [headCost,peel h j d (R d) a (hr d hd),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [sigma,charged,if_neg ha,mul_zero,sum_const_zero]

theorem low_moment (hm : 0 < M) (data : LiftData) (grid : SupGrowth) (hd : 1 ≤ D) :
    ∃ L : ℝ, D ≤ L ∧ ∀ {s w k j : ℕ}, s+w = k → ∀ {U : R5 k → ℝ}, (∀ d, 0 ≤ U d) →
      Cover M s j w U D → N 4.15 (sigma s j w U) ≤ L*frontCost s w := by
  obtain ⟨B,hB,h⟩ := grid
  obtain ⟨C,hC,hc⟩ := Alphabet.low_growth M hm data
  let L := 3^M*(C*D)*B
  have he : D ≤ L := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hB)
    exact (le_mul_of_one_le_left (by positivity) hC).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨L,he,fun {s w k j} he {U} hu hcov => ?_⟩
  obtain ⟨R,t,ht,hM,ht',hr,n,A,b,ha,hb,hc'⟩ := hcov
  have hh (x : ℝ) := charge_N hu ht hM (fun i => (ha i).2.2) hC hb hc'
    (fun i => hc (A i) (ha i).1 (ha i).2.1 t ht') x
  rw [sigma_peel (by omega) hr]
  refine (pieces (by norm_num : (1:ℝ) ≤ 4.15) _ _ (fun n => weight_nonneg ..)
    (fun n => charged w U R (branch w s n 0))
    (fun n a => charged_nn hu R _ _ _) (fun n _ => hh _)).trans ?_
  rw [weight_sum]
  refine (mul_le_mul_of_nonneg_left (h w 0) (by positivity)).trans ?_
  unfold L frontCost
  rw [mul_pow]
  exact le_of_eq (by ring)

def Sources (M : ℕ) (D : ℝ) :=
  ∀ k j : ℕ, 0 < k → k ≤ j → ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧
    ∀ w < k, ∀ s, s+w = k →
      Cover M s j w U D ∧
      ∀ r, j ≤ s+r → s+r ≤ j+1 → Prefix s r j k w U D

theorem profiles (hm : 0 < M) (data : LiftData) (grid : SupGrowth) (hd : 1 ≤ D)
    (h : Sources M D) : ∃ L : ℝ, 1 ≤ L ∧ Profiles L := by
  obtain ⟨L,hL,h₀⟩ := low_moment hm data grid hd
  refine ⟨L,hd.trans hL,fun k j hk hj => ?_⟩
  obtain ⟨U,hu,hU⟩ := h k j hk hj
  refine ⟨U,hu,fun w hw s hs => ?_⟩
  obtain ⟨hc,hp⟩ := hU w hw s hs
  refine ⟨h₀ hs hu hc,fun r h₁ h₂ B hb x a ha p hq m h₃ c => ?_⟩
  exact (hp r h₁ h₂ B hb x a ha p hq m h₃ c).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by unfold tailCost; positivity))
      (mul_nonneg (pos ..) (head_nn hu ..)))

end
end CountingV3.Projected
