module

public import CountingV3.LiftGrid

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Control of translations in the normalized second moment. Only
the one-digit polynomial is differentiated via its Lipschitz bound. -/
variable {s : ℕ} {B d : ℝ}

def diff (s : ℕ) (x y : ℝ) (a : R5 s) := |phi s x a - phi s y a|

theorem step_diff (hd : 1 ≤ d) (hb : 1 ≤ B)
    (h : ∀ s x, N 2 (phi s x) ≤ B*d^s) (x y : ℝ) :
    N 2 (diff s x y) ≤ (1+cost 1)*B*d^s*|x-y| := by
  let L := 1+cost 1
  have hc := cost_nonneg 1
  have hd' := zero_lt_one.trans_le hd
  have hb' := zero_lt_one.trans_le hb
  have hl : 0 < L := by unfold L; linarith
  induction s generalizing x y with
  | zero =>
    have he : words 0 = {0} := by decide +kernel
    have hh : diff 0 x y = fun _ => 0 := by ext; simp [diff,phi,liftAbs,digitProduct,he]
    rw [hh,N_const (by norm_num) _ le_rfl]
    positivity
  | succ s ih =>
    rw [add_comm s 1]
    let C := L*B*d^s*|x-y|
    have hc' : 0 ≤ C := by unfold C; positivity
    suffices h₁ : ∀ a : R5 1, N 2 (fun u : R5 s => diff (1+s) x y (join a u)) ≤ C by
      have hh := conditional (by norm_num : (0:ℝ)<2)
        (f := diff (1+s) x y) (g := fun _ : R5 1 => C)
        (fun _ => abs_nonneg _) (fun _ => hc') h₁
      rw [N_const (by norm_num) _ hc'] at hh
      refine hh.trans ?_
      unfold C L
      gcongr; omega
    intro a
    let u k := branch 1 s k (x+a.val)
    let v k := branch 1 s k (y+a.val)
    let F (k : ℕ) (w : R5 s) :=
      (cost 1 * |x-y|/20)*phi s (u k) w + (5/2)*diff s (u k) (v k) w
    have hu (k) : |u k - v k| = |x-y|/10 := by
      unfold u v branch
      rw [← sub_div,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,pow_one,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)]
    have hf (k w) : 0 ≤ F k w := add_nonneg
      (mul_nonneg (by positivity) (pos ..)) (mul_nonneg (by norm_num) (abs_nonneg _))
    have hg (w : R5 s) : diff (1+s) x y (join a w) ≤ ∑ k ∈ range 2, F k w := by
      rw [diff,phi_join,phi_join,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
      let r := weight 1 s k (x+a.val)
      let t := weight 1 s k (y+a.val)
      have hr : |r-t| ≤ cost 1*|x-y|/20 := by
        unfold r t weight
        rw [← sub_div,abs_div,pow_one (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hh := (abs_norm_sub_norm_le _ _).trans (product_lip 1 (u k) (v k))
        rw [hu] at hh
        exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)
      have ht : |t| ≤ 5/2 := by
        rw [abs_of_nonneg (weight_nonneg ..)]
        unfold weight
        rw [pow_one (2:ℝ)]
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by norm_num)
        simp [words_card]
      change |r * phi s (u k) w - t * phi s (v k) w| ≤ _
      rw [show r * phi s (u k) w - t * phi s (v k) w =
        (r-t)*phi s (u k) w + t*(phi s (u k) w-phi s (v k) w) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (pos ..)]
      exact add_le_add (mul_le_mul_of_nonneg_right hr (pos ..)) (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
    refine (N_mono (by norm_num : (0:ℝ) < 2) (fun _ => abs_nonneg _) hg).trans
      ((N_sum (by norm_num) (range 2) F (fun a _ => hf a)).trans ?_)
    refine (sum_le_card_nsmul _ _ (C/2) ?_).trans (by rw [card_range,nsmul_eq_mul]; push_cast; linarith)
    intro k _
    have hv (w) : 0 ≤ diff s (u k) (v k) w := abs_nonneg _
    refine (N_add (by norm_num : (1:ℝ) ≤ 2)
      (fun w => mul_nonneg (by positivity) (pos s (u k) w))
      (fun w => mul_nonneg (by norm_num : (0:ℝ) ≤ 5/2) (hv w))).trans ?_
    rw [N_mul (by norm_num) (by positivity) (pos _ _),N_mul (by norm_num) (by norm_num) hv]
    have hi := ih (u k) (v k)
    rw [hu] at hi
    refine (add_le_add (mul_le_mul_of_nonneg_left (h s (u k)) (by positivity))
      (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 5/2))).trans ?_
    unfold C L
    linarith only [show 0 ≤ B*d^s*|x-y| by positivity,
      show 0 ≤ cost 1*B*d^s*|x-y| by positivity]

end
end CountingV3.Slope
