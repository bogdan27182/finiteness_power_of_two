module

public import CountingV3.BlockTail

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
theorem N_raw {l : ℕ} (T : Finset (R5 l)) {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    {f : R5 l → ℝ} (hf : ∀ a, 0 ≤ f a) (h : N p f ≤ b) : Raw T p b f := by
  have hh := (N_le hp hf hb).mp h
  rw [av,div_le_iff₀ (by positivity),mul_comm _ ((5:ℝ)^l)] at hh
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun a _ _ => rpow_nonneg (hf a) p)).trans hh

theorem maximal {S : PairGrid.Class} {T p : ℝ} (h : A.Scalars S T) (ht : 1 ≤ T)
    (ha : A.Positive) (data : LiftData) (hp : 2 ≤ p) (hr : Rate T p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ l : ℕ, ∀ M : ℝ, B ≤ M →
      PairGrid.MomentB (PairGrid.slopes S l) p M := by
  obtain ⟨C,hc,hx⟩ := A.X_growth h ht data hp hr
  have hc' : 0 < C := by linarith
  have hp' : 0 < p := by linarith
  have hb : (15:ℝ)^A.m ≤ 15^A.m*(1+C) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨15^A.m*(1+C),(one_le_pow₀ (by norm_num)).trans hb, fun l M hm s hs => ?_⟩
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  rw [exp_nat_mul,exp_log (by norm_num)]
  by_cases h₀ : s < A.m
  · refine ⟨fun _ => 15^s,fun _ => by positivity,N_raw _ hp' (by positivity)
      (fun _ => by positivity) ?_,fun a _ _ c x => PairGrid.coarse ..⟩
    rw [N_const hp' _ (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num) h₀.le).trans (hb.trans (hm.trans
      (le_mul_of_one_le_right hm'.le (one_le_pow₀ (by norm_num)))))
  let i := A.m*(s/A.m)
  have he : i+s%A.m = s := Nat.div_add_mod _ _
  have hi : A.m ≤ i := by
    have := Nat.mod_lt s A.mp
    have h₁ := Nat.div_pos (le_of_not_gt h₀) A.mp
    exact Nat.le_mul_of_pos_right _ h₁
  have hil : i ≤ l := by omega
  have hi' : A.m ∣ i := dvd_mul_right ..
  let F (a : R5 l) := A.X S i 0 a.val
  have hf (a) : 0 ≤ F a := A.X_nn ..
  have hg (a) : 0 < 1+F a := by have := hf a; positivity
  refine ⟨fun a => 15^A.m*(1+F a),fun a => mul_pos (by positivity) (hg a),
    N_raw _ hp' (by positivity) (fun a => mul_nonneg (by positivity) (hg a).le) ?_,?_⟩
  · have hh : N p F ≤ C*4.17643^i := by
      rw [show F = _ from rfl,N_down hil p (A.X S i 0)]
      exact hx i hi' hi 0
    rw [N_mul hp' (by positivity) (fun a => (hg a).le)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((N_add (by linarith : 1 ≤ p)
      (fun _ => zero_le_one) hf).trans ?_) (by positivity)
    rw [N_const hp' _ zero_le_one,add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by norm_num)) (hh.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hc'.le))
  intro a hu ht c x
  have hh : PairGrid.affine a s c x ≤ 15^(s%A.m)*PairGrid.affine a i c x := by
    simpa only [he] using cut a i (s%A.m) c x
  have hx' : PairGrid.affine a i c x ≤ F a := A.maximal_pt h.1 ha hi' hi hil a hu ht c x
  refine hh.trans (mul_le_mul_of_nonneg_left hx' (by positivity) |>.trans ?_)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ A.mp).le)
    (by linarith) (hf _) (by positivity)

end Alphabet

end
end CountingV3.Weighted
