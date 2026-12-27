module

public import EvenPowerDigits.Dimension.Paper.Scale

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

open scoped Topology

variable (S : System) {q : ℕ}

theorem order_gt (hq : 2 ≤ q) : 1 < (q:ℝ) := by exact_mod_cast hq

/-- D_q and the extra depth C-e. -/
def Dq (hq : 2 ≤ q) := S.τ (order_gt hq) / ((q:ℝ)-1)
def extraDepth := S.separatedDepth - S.e

def η (hq : 2 ≤ q) := logb S.p S.D.card - S.e * Dq S hq
def gain (hq : 2 ≤ q) := 3 * η S hq / (4 * extraDepth S)

theorem depth_lt : S.e < S.separatedDepth := by
  by_contra! h
  have he : S.P ≤ S.base := Nat.le_mul_of_pos_right _ (by have := S.extra;omega)
  exact (S.separatedDepth_lt.trans_le (Nat.pow_le_pow_right S.prime.pos h)).not_ge he

theorem extra_pos : 0 < extraDepth S := Nat.sub_pos_of_lt (depth_lt S)

theorem depths (n : ℕ) : S.e*n + extraDepth S*n = S.separatedDepth*n := by
  rw [← add_mul,extraDepth,Nat.add_sub_of_le (depth_lt S).le]

theorem gain_exact (hq : 2 ≤ q) (n : ℕ) :
    gain S hq * (extraDepth S*n:ℕ) = 3*η S hq*n/4 := by
  have hd : (0:ℝ) < extraDepth S := by exact_mod_cast extra_pos S
  unfold gain
  rw [Nat.cast_mul]
  field_simp

theorem Dq_eq (hq : 2 ≤ q) : Dq S hq * ((q:ℝ)-1) = S.τ (order_gt hq) :=
  div_mul_cancel₀ _ (sub_pos.mpr (order_gt hq)).ne'

theorem Dq_limit : Tendsto (fun j : ℕ => Dq S (q := j+2) (by omega)) atTop (𝓝 S.σ) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu := (ht.const_div_atTop S.σ).const_add S.σ
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro j
    exact (S.compare_moments (order_gt (show 2 ≤ j+2 by omega))).1
  intro j
  refine (S.compare_moments (order_gt (show 2 ≤ j+2 by omega))).2.1.trans_eq ?_
  push_cast
  rw [show (j:ℝ)+2-1 = j+1 by ring]
  field_simp
  ring

theorem choose_q (h : S.σ < S.star) :
    ∃ (q : ℕ) (hq : 2 ≤ q), 0 < η S hq ∧ 0 < gain S hq ∧
      Dq S hq - S.σ < gain S hq * (1-S.σ) / 100 := by
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h
  have hd : (0:ℝ) < extraDepth S := by exact_mod_cast extra_pos S
  have he : (0:ℝ) < S.e := by exact_mod_cast S.exponent
  have he' : 0 < logb S.p S.D.card - S.e * S.σ := sub_pos.mpr ((lt_div_iff₀' he).mp hu)
  have ht := ((Dq_limit S).const_mul (S.e:ℝ)).const_sub (logb S.p S.D.card)
  have hg := (ht.const_mul 3).div_const (4 * extraDepth S)
  have hw := sub_pos.mpr hl
  have hh := ((Dq_limit S).sub_const S.σ).eventually_lt ((hg.mul_const (1-S.σ)).div_const 100)
    (by rw [sub_self]; positivity)
  obtain ⟨j,h₁,h₂⟩ := ((ht.eventually (lt_mem_nhds he')).and hh).exists
  have hj : 2 ≤ j+2 := by omega
  have hη : 0 < η S hj := h₁
  exact ⟨j+2,hj,hη,by unfold gain; positivity,h₂⟩

end
end EvenPowerDigits.Dim.Paper
