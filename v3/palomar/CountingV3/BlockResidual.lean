module

public import CountingV3.BlockFibers

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

variable {S : PairGrid.Class} {T H d p : ℝ} {k : ℕ}

theorem high_sq (hi : A.m ∣ i) (hm : A.m ≤ j) (hj : j ≤ i) (hk : k ≤ j)
    {B : R5 j → ℝ} (hB : ∀ x ξ, ‖ft (Slope.phi j x) ξ‖ ≤ B ξ) (x : ℝ) (a : R5 i) :
    av (fun u : R5 j => |high k (A.Y S (i+j) x) (Slope.join a u)|^2) ≤
      (4*5^A.m * A.noiseW k B a.val) * A.Y S i x a ^ 2 := by
  by_cases ha : Slope.good S a
  · obtain ⟨F,r,c,y,hF,hr,he⟩ := A.split_Y hi (hm.trans hj) hj ha x
    let G w := A.V j (c w) (y w) (a.val:R5 j)
    let L := √(4*5^A.m * A.noiseW k B a.val)
    have hl : 0 ≤ L := sqrt_nonneg _
    have he' : L^2 = 4*5^A.m * A.noiseW k B a.val :=
      Real.sq_sqrt (mul_nonneg (by positivity) (A.noise_nn ..))
    let g (w : ℕ × ℕ) (u : R5 j) := G w (u*A.valAt i w.1)
    have h₀ (w) (hw : w ∈ F) :
        N 2 (fun u : R5 j => |high k (g w) u|) ≤ L := by
      rw [N_sq (fun _ => abs_nonneg _) hl,he']
      simp_rw [sq_abs]
      exact (high_bounded hk hm (hF w hw).2 (G w)).trans
        (mul_le_mul_of_nonneg_left (A.noise_bound hk hB _ _ _) (by positivity))
    have h₁ (u : R5 j) : |high k (A.Y S (i+j) x) (Slope.join a u)| ≤
        ∑ w ∈ F, r w * |high k (g w) u| := by
      simp only [high,P,inc_join hk,he]
      rw [av_sum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w hw => ?_)
      rw [av_mul,← mul_sub,abs_mul,abs_of_nonneg (hF w hw).1]
    rw [← he',← mul_pow,← N_sq (fun _ => abs_nonneg _) (mul_nonneg hl (A.Y_nn ..)),← hr]
    refine (N_mono (by norm_num) (fun _ => abs_nonneg _) h₁).trans ?_
    refine (N_sum (by norm_num : (1:ℝ) ≤ 2) F (fun w (u : R5 j) => r w * |high k (g w) u|)
      (fun w hw _ => mul_nonneg (hF w hw).1 (abs_nonneg _))).trans ?_
    rw [mul_comm L,sum_mul]
    refine sum_le_sum fun w hw => ?_
    rw [N_mul (by norm_num) (hF w hw).1 (fun _ => abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h₀ w hw) (hF w hw).1
  simp only [high,P,inc_join hk,Y,good_join (A.hm.trans (hm.trans hj)),ha,if_false,av_const,
    sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,le_refl]

theorem residual (h : A.Core S T H d 3.5) (ht : 1 ≤ T)
    (hi : A.m ∣ i) (hj : j ≤ i) (hj' : A.m ∣ j) (hm : A.m ≤ j)
    (hk : k ≤ j) (hp : 2 ≤ p) {B : R5 j → ℝ}
    (hB : ∀ x ξ, ‖ft (Slope.phi j x) ξ‖ ≤ B ξ) (x : ℝ) :
    av (fun a => |high k (A.Y S (i+j) x) a|^p) ≤
      (1*T^j)^(p-2)*((1*T^i)^(2*p/3.5) *
        (N p (A.Y S i x) ^ (p*(3/7:ℝ)) * (4*5^A.m*N 1.75 (A.noiseW k B)))) := by
  have ht' := zero_lt_one.trans_le ht
  let R (a : R5 i) := 4*5^A.m * A.noiseW k B a.val
  have hg (a) : 0 ≤ R a := mul_nonneg (by positivity) (A.noise_nn ..)
  have hh := mixed hp (A.Y_nn S i x) hg (by positivity) (A.sup_Y h ht hi x)
  unfold R at hh
  rw [N_mul (by norm_num) (by positivity) (fun _ => A.noise_nn ..),N_down hj] at hh
  rw [one_mul,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [av_join (i := i) (j := j),← av_mul]
  refine av_mono fun a => ?_
  have h₀ := interpolate hp (fun _ => abs_nonneg _) (mul_nonneg (by positivity) (A.Y_nn ..))
    (A.high_top h hi hm hj hj' hk x a) (A.high_sq (S := S) hi hm hj hk hB x a)
  refine h₀.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (A.Y_nn ..)]
  have he : A.Y S i x a ^ p = A.Y S i x a ^ (p-2) * A.Y S i x a ^ 2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (A.Y_nn ..) (by linarith : 0 ≤ p-2) (by norm_num),
      sub_add_cancel]
  rw [he]
  ring

end Alphabet

end
end CountingV3.Weighted
