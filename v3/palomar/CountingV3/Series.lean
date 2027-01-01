module

public import CountingV3.SlopeMoments

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

namespace Series
variable (F : Series) {m k s N : ℕ}

theorem nonneg (i) : 0 ≤ F.wt i := (norm_nonneg _).trans (F.dom _)

def tail (k : ℕ) := ∑' j, F.wt (j+k)

theorem tail_small {ε : ℝ} (he : 0 < ε) : ∀ᶠ k in atTop, F.tail k < ε :=
  (tendsto_sum_nat_add F.wt).eventually (gt_mem_nhds he)

theorem tail_bound (g : ℕ → ℂ) (hg : ∀ i, ‖g i‖ ≤ F.wt i) (k : ℕ) :
    ‖(∑' i, g i) - ∑ i ∈ range k, g i‖ ≤ F.tail k := by
  have h := Summable.of_norm_bounded F.summable hg
  rw [← h.sum_add_tsum_nat_add k,add_sub_cancel_left]
  have hh := ((summable_nat_add_iff k).mpr h).norm
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum (fun _ => hg _)
    ((summable_nat_add_iff k).mpr F.summable))

def trunc (hm : 8 ≤ m) (hk : 0 < k) : Alphabet where
  m := m
  hm := hm
  size := k
  hs := hk
  val i := F.freq i.val
  coef i := F.coef i.val
  mass i := F.wt i.val
  dominates i := F.dom i.val

variable (hm : 8 ≤ m) (hk : 0 < k)

theorem len : (F.trunc hm hk).count m = k := by
  simp [Alphabet.count,trunc,Nat.div_self (show 0 < m by omega)]

theorem slots (i : ℕ) (hi : i < k) :
    (F.trunc hm hk).valAt m i = F.freq i ∧
    (F.trunc hm hk).W m i = F.wt i ∧ (F.trunc hm hk).C m i = F.coef i := by
  simp [Alphabet.valAt,Alphabet.W,Alphabet.C,Alphabet.ix,Alphabet.muls,Alphabet.digit,
    trunc,Nat.div_self (show 0 < m by omega),Nat.mod_eq_of_lt hi]

theorem uniform_error (h : F.Fits s) (x : ℝ) :
    ‖Sample.err (F.trunc hm hk) s x‖ ≤ F.tail k := by
  let g (i : ℕ) := F.coef i * e ((F.freq i:ℝ)*(-x))
  have he : (F.trunc hm hk).polyC m (-x) = ∑ i ∈ range k, g i := by
    rw [Alphabet.polyC,Alphabet.poly,len]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,_,h₂⟩ := F.slots hm hk i (mem_range.mp hi)
    rw [h₁,h₂]
  change ‖(↑‖digitProduct s x‖:ℂ) - (F.trunc hm hk).polyC m (-x)‖ ≤ _
  rw [h x,he]
  exact F.tail_bound g (fun i => by simpa [g,_root_.norm_mul,norm_e] using F.dom i) k

theorem poly_bound (x : ℝ) :
    ‖(F.trunc hm hk).polyW m x‖ ≤ ‖F.weightPoly x‖ + F.tail k := by
  let g (i : ℕ) := (F.wt i:ℂ) * e ((F.freq i:ℝ)*x)
  have he : (F.trunc hm hk).polyW m x = ∑ i ∈ range k, g i := by
    rw [Alphabet.polyW,Alphabet.poly,len]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂,_⟩ := F.slots hm hk i (mem_range.mp hi)
    rw [h₁,h₂]
  rw [he]
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ?_)
  exact F.tail_bound g (fun i => by simp [g,_root_.norm_mul,norm_e,abs_of_nonneg (F.nonneg i)]) k

/-- On a grid of size N each coefficient of the residual is bounded
by its uniform norm. We choose the cutoff after fixing the grid. -/
theorem finite_model [NeZero N] (h : F.Fits s) {ε : ℝ}
    (ht : F.tail k ≤ ε / N) :
    ∃ (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i), (∑ z, u z) ≤ ε ∧
      (ofAlphabet (full (F.trunc hm hk) u hu) m).Model s N := by
  have hp := npos (N := N)
  have ht₀ : 0 ≤ F.tail k := tsum_nonneg fun _ => F.nonneg _
  let u := fun _ : ZMod N => F.tail k
  have hu : ∀ i, 0 ≤ u i := fun _ => ht₀
  refine ⟨u,hu,?_,model (F.trunc hm hk) u hu ?_⟩
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ hp).mp ht
  intro x ξ
  rw [dft,norm_div,Complex.norm_natCast,div_le_iff₀ hp]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => F.tail k) ?_).trans ?_)
  · intro a _
    rw [_root_.norm_mul,ch,norm_e,mul_one]
    exact F.uniform_error hm hk h _
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm]

end Series

end
end CountingV3.Projected
