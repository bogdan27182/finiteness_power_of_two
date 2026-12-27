module

public import CountingV3.ZeroPrefix

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
variable {S : PairGrid.Class} {T p : ℝ}

theorem deleted_le (h : A.Scalars S T) (x : ℝ) :
    (∑ v ∈ A.deleted, A.W A.m v) * liftAbs A.m x ≤ 1/2 * 4.17643^A.m := by
  obtain ⟨M,B,_,hg,hb⟩ := h.2.2.2
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => A.W_nn ..)) hb
  apply mesh hg (fun z => by simpa using CountingV3.lift_add A.m z 1)
    (div_nonneg (cost_nonneg _) (by positivity)) _ x
  intro u v
  have hh := (le_abs_self _).trans (Slope.lift_lip A.m u v)
  rw [div_mul_eq_mul_div]
  linarith

theorem X_step (h : A.Scalars S T) (hp : 1 ≤ p) (hj : 8 ≤ j) {B : ℝ} (hb : 0 ≤ B)
    (ih : ∀ x, N p (A.X S j x) ≤ B) (x : ℝ) :
    N p (A.X S (A.m+j) x) ≤ N p (A.Y S (A.m+j) x) + B*(1/2*4.17643^A.m) := by
  rw [show A.X S (A.m+j) x = _ from funext (A.X_eq h hj x)]
  have hw (v n : ℕ) := mul_nonneg (A.W_nn A.m v) (CountingV3.weight_nonneg A.m j n x)
  refine (N_add hp (A.Y_nn S (A.m+j) x) (fun a => sum_nonneg fun v _ =>
    sum_nonneg fun n _ => mul_nonneg (hw v n) (A.X_nn ..))).trans (add_le_add le_rfl ?_)
  refine (N_sum hp _ _ (fun v _ a => sum_nonneg fun n _ =>
    mul_nonneg (hw v n) (A.X_nn ..))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.deleted_le h x) hb)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← CountingV3.weight_sum A.m j x,mul_sum]
  refine pieces hp _ _ (hw v)
    (fun n (a : R5 (A.m+j)) => A.X S j (branch A.m j n x) a.val) (fun _ _ => A.X_nn ..) ?_
  intro n _
  rw [N_down (Nat.le_add_left _ _) p (A.X S j _)]
  exact ih _

theorem X_growth (h : A.Scalars S T) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : Rate T p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, A.m ∣ s → A.m ≤ s → ∀ x, N p (A.X S s x) ≤ C*4.17643^s := by
  obtain ⟨D,hd,hy⟩ := A.Y_growth h ht data hp hr
  let C := max (2*D) (T^A.m)
  have hc : 2*D ≤ C := le_max_left ..
  have h₁ : 1 ≤ C := by linarith
  have hp' : 0 < p := by linarith
  have ht' := zero_lt_one.trans_le ht
  refine ⟨C,h₁,fun s => ?_⟩
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs h₀ x
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h₀
    by_cases hj : j = 0
    · subst j
      rw [add_zero]
      have hh (a : R5 A.m) : A.X S A.m x a ≤ T^A.m := by
        unfold X
        split
        · exact A.first_V h.2.1 _ _ ‹_›
        positivity
      refine (N_mono hp' (A.X_nn S A.m x) hh).trans ?_
      rw [N_const hp' _ (by positivity)]
      exact (le_max_right ..).trans (le_mul_of_one_le_right (zero_le_one.trans h₁)
        (one_le_pow₀ (by norm_num)))
    have hdj : A.m ∣ j := (Nat.dvd_add_iff_right dvd_rfl).mpr hs
    have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdj
    have h₃ := A.mp
    refine (A.X_step h (by linarith : 1 ≤ p) (A.hm.trans hm) (by positivity)
      (ih j (by omega) hdj hm) x).trans ?_
    have h₄ := (hy _ hs x).trans (mul_le_mul_of_nonneg_right
      (show D ≤ C/2 by linarith) (by positivity))
    rw [pow_add] at h₄ ⊢
    linarith only [h₄]
end Alphabet

end
end CountingV3.Weighted
