module

public import CountingV3.Series

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

namespace Series
variable (F : Series) {m k : ℕ}

theorem total_nn (s c z) : 0 ≤ F.total s c z :=
  tsum_nonneg fun i => by split; exact F.nonneg _; exact le_rfl

theorem partial_le {g : ℕ → ℝ} (k : ℕ) {b : ℝ} (hp : ∀ i, 0 ≤ g i)
    (hb : ∀ i, g i ≤ b*F.wt i) : ∑ i ∈ range k, g i ≤ ∑' i, g i :=
  (Summable.of_nonneg_of_le hp hb (F.summable.mul_left b)).sum_le_tsum _ (fun i _ => hp i)

variable (hm : 8 ≤ m) (hk : 0 < k)
theorem trunc_norm : (ofAlphabet (F.trunc hm hk) m).norm ≤ ∑' i, F.wt i := by
  change (∑ i ∈ range ((F.trunc hm hk).count m), (F.trunc hm hk).W m i) ≤ _
  rw [len]
  exact le_trans (sum_le_sum (fun i hi => (F.slots hm hk i (mem_range.mp hi)).2.1.le))
    (F.summable.sum_le_tsum _ (fun _ _ => F.nonneg _))

theorem trunc_total (s c z) :
    (ofAlphabet (F.trunc hm hk) m).total s c z ≤ F.total s c z := by
  unfold Law.total Law.selected ofAlphabet total
  simp only [len,sum_filter]
  refine le_trans (sum_le_sum ?_) (F.partial_le k (b := 1) ?_ ?_)
  · intro i hi
    obtain ⟨h₁,h₂,_⟩ := F.slots hm hk i (mem_range.mp hi)
    rw [h₁,h₂]
  · intro i; split; exact F.nonneg _; exact le_rfl
  · intro i; rw [one_mul]; split; exact le_rfl; exact F.nonneg _

theorem trunc_mass (c) : (F.trunc hm hk).massAt m c ≤ F.mass m c := by
  rw [Alphabet.massAt,Alphabet.words,len,sum_filter,mass]
  refine le_trans (sum_le_sum ?_) (F.partial_le k (b := 1) ?_ ?_)
  · intro i hi
    obtain ⟨h₁,h₂,_⟩ := F.slots hm hk i (mem_range.mp hi)
    rw [h₁,h₂]
  · intro i; split; exact F.nonneg _; exact le_rfl
  · intro i; rw [one_mul]; split; exact le_rfl; exact F.nonneg _

theorem trunc_value (c x a) : (F.trunc hm hk).V m c x a 0 ≤ F.value m c x a := by
  rw [Alphabet.V,Alphabet.words,len,sum_filter,value]
  refine le_trans (sum_le_sum ?_) (F.partial_le k (b := 3^m) ?_ ?_)
  · intro i hi
    obtain ⟨h₁,h₂,_⟩ := F.slots hm hk i (mem_range.mp hi)
    rw [h₁,h₂]
  · intro i; split; exact mul_nonneg (F.nonneg _) (pos ..); exact le_rfl
  · intro i
    rw [mul_comm ((3:ℝ)^m)]
    split
    · exact mul_le_mul_of_nonneg_left (lift_max ..) (F.nonneg _)
    exact mul_nonneg (F.nonneg _) (by positivity)

theorem trunc_psi (x) :
    Slope.N 3 ((F.trunc hm hk).psi m x) ≤ Slope.N 3 (F.psi m x) + F.tail k := by
  have hn : 0 ≤ F.tail k := tsum_nonneg fun _ => F.nonneg _
  have hp (a : R5 m) : 0 ≤ F.psi m x a := by unfold psi; positivity
  have hh (a : R5 m) : (F.trunc hm hk).psi m x a ≤ F.psi m x a + F.tail k := by
    unfold Alphabet.psi Alphabet.lift psi
    refine (div_le_div_of_nonneg_right
      (sum_le_sum fun v _ => F.poly_bound hm hk _) (by positivity)).trans ?_
    rw [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity)]
  refine (N_mono (by norm_num) ((F.trunc hm hk).psi_nn _ _) hh).trans ?_
  exact (N_add (by norm_num) hp (fun _ => hn)).trans (by rw [N_const (by norm_num) _ hn])

end Series

end
end CountingV3.Projected
