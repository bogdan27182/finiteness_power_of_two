module

public import CountingV3.LowIndices

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {r j k s w B : ℕ}

def headCost (j : ℕ) (U : R5 k → ℝ) (a : R5 s) (d : R5 k) :=
  U d * phi k 0 (2^j*(a.val:R5 k)*d)

def sigma (s j w : ℕ) (U : R5 k → ℝ) (a : R5 s) :=
  if ¬5 ∣ a.val then ∑ d ∈ residues k w, headCost j U a d else 0

def tailCost (r j k : ℕ) :=
  (2.500001 * √2.56365)^(r-(j-k)) * 3.27045^(2*(j-k))

def frontCost (s w : ℕ) := ((1.81:ℝ)*2.500032)^w * 4.7163^s

theorem head_nn {U : R5 k → ℝ} (hu : ∀ d, 0 ≤ U d) (j : ℕ) (a : R5 s) (d : R5 k) :
    0 ≤ headCost j U a d := mul_nonneg (hu _) (pos ..)

theorem sigma_nn {U : R5 k → ℝ} (hu : ∀ d, 0 ≤ U d) (s j w : ℕ) (a : R5 s) :
    0 ≤ sigma s j w U a := by
  unfold sigma
  split
  · exact sum_nonneg fun _ _ => head_nn hu ..
  exact le_rfl

/-- Conditional estimate for a single prefix, a single nonzero kernel
frequency and a prescribed carry. No restriction on the high digits. -/
def Prefix (s r j k w : ℕ) (U : R5 k → ℝ) (D : ℝ) :=
  ∀ B, ¬5 ∣ B → ∀ x, ∀ a : R5 s, ¬5 ∣ a.val → ∀ p : ℕ, ¬5 ∣ p →
    ∀ m ∈ slice k w, ∀ c : ℤ,
    extension r j k B x a p m c ≤ D * tailCost r j k *
      (phi s x (a*p) * headCost j U a (lowD (s+r) k B p m))

theorem conditional_slab (hs : 0 < s) (hw : w < k) (hb : ¬5 ∣ B)
    {U : R5 k → ℝ} (hu : ∀ d, 0 ≤ U d) {D : ℝ} (hd : 1 ≤ D)
    (h : Prefix s r j k w U D) (J : ℕ) (x : ℝ) (a : R5 s) :
    mix k (fun (u : R5 r) (ξ : R5 j) => slab k w J B x (join a u) ξ) ≤
      (2*D*tailCost r j k) * (allA s J x a * sigma s j w U a) := by
  by_cases ha : ¬5 ∣ a.val
  · obtain ⟨V,hV⟩ := slab_bound hs r j k w J B x a ha
    rw [allA,if_pos ha,sum_mul,mul_sum]
    refine hV.trans (sum_le_sum fun p hp => ?_)
    have hp' := (mem_filter.mp hp).2
    refine le_trans (sum_le_sum fun m hm => h B hb x a ha p hp' m hm (V p)) ?_
    have ht : 0 ≤ D*tailCost r j k := by unfold tailCost; positivity
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (low_sum (s+r) hb hp' hw (headCost j U a) (head_nn hu j a)) (pos ..)) ht).trans ?_
    rw [sigma,if_pos ha]
    exact le_of_eq (by ring)
  have he (u : R5 r) : ¬¬5 ∣ (join a u).val :=
    fun hu => ha ((join_unit hs a u).mp (by simpa using unit_nat (s+r) hu))
  simp only [slab,he,if_false,allA,ha,zero_mul,mul_zero,mix,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sum_const_zero,av_const,Real.sqrt_zero,le_refl]

theorem slab_mix (hs : 0 < s) (hw : w < k) (hb : ¬5 ∣ B)
    {U : R5 k → ℝ} (hu : ∀ d, 0 ≤ U d) {D E : ℝ} (hd : 1 ≤ D)
    (h : Prefix s r j k w U D)
    (hl : N 4.15 (sigma s j w U) ≤ D*frontCost s w) (J : ℕ) (x : ℝ)
    (he : N orderA (allA s J x) ≤ E*3.95541^s) :
    mix k (fun (a : R5 (s+r)) (ξ : R5 j) => slab k w J B x a ξ) ≤
      (2*D*tailCost r j k) * (E*3.95541^s * (D*frontCost s w)) := by
  rw [mix_cond (s := s)]
  refine (N_mono (by norm_num : (0:ℝ)<2) (fun _ => mix_nn ..)
    (conditional_slab hs hw hb hu hd h J x)).trans ?_
  have ht : 0 ≤ 2*D*tailCost r j k := by unfold tailCost; positivity
  rw [N_mul (by norm_num) ht (fun a => mul_nonneg (all_nn ..) (sigma_nn hu ..))]
  exact mul_le_mul_of_nonneg_left ((product_N (all_nn s J x) (sigma_nn hu s j w)).trans
    (mul_le_mul he hl (nn _ (sigma_nn hu s j w)) ((nn _ (all_nn s J x)).trans he))) ht

end
end CountingV3.Projected
