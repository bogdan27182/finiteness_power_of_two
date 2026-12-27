module

public import CountingV3.TerminalPhase

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s r k w : ℕ} {m : ℤ}

theorem factor_terminal (hs : s+w = k) (hm : m ∈ slice k w)
    (B p v : ℕ) (a : R5 s) (u : R5 r) (hk : k ≤ s+r) (b : R5 0) :
    factor (↑(join a u).val:R5 k) ↑(p+10^s*v) (phaseD (s+r) k (-m*B) (p+10^s*v))
      (pack (0:R5 k) b) =
    headCost k (supFT k) a (lowD (s+r) k B p m) := by
  have he : pack (0:R5 k) b = (0:R5 k) := by
    have hh : b.val < 1 := b.val_lt
    simp [pack,show b.val = 0 by omega]
  rw [factor,he,zero_mul,add_zero,sub_zero]
  change supFT k (lowD (s+r) k B (p+10^s*v) m) *
    phi k 0 (2^k*lowD (s+r) k B (p+10^s*v) m*(↑(join a u).val:R5 k)) = _
  rw [low_constant hs hm,mul_right_comm,headCost,mul_assoc,mul_assoc ((2:R5 k)^k),
    arg_constant hs hm _ _ _ a u hk]

theorem terminal (hs : s+w = k) (hs' : 0 < s) (hk : k ≤ s+r)
    {U : R5 k → ℝ} (hu : ∀ d, supFT k d ≤ U d)
    {D : ℝ} (hd : 1 ≤ D) : Splits s r k k w U D := by
  intro B _ x a _ p hp m hm c
  rw [Nat.sub_self]
  let d := lowD (s+r) k B p m
  let z := x + ↑(a.val*p)
  let H := headCost k (supFT k) a d
  have hn (d : R5 k) : 0 ≤ supFT k d := (norm_nonneg _).trans (ft_le 0 d)
  have hH : 0 ≤ H := head_nn hn _ _ _
  let g (n : Fin (2^s)) (u : R5 r) (_ : R5 0) :=
    ∑ v ∈ fiber r c, phi r (branch s r n z) (shiftArg s a p v u)
  choose e he using fun v => shift_perm (r := r) hs' a hp v
  refine Expands.sum _ g (fun n => weight s r n z*H) (fun _ => 1) _
    (fun n => mul_nonneg (weight_nonneg ..) hH) (fun _ => zero_le_one) ?_ ?_ ?_
  · intro u b
    refine ⟨sum_nonneg fun _ _ => term_nn ..,le_of_eq ?_⟩
    rw [prefixArray]
    simp only [productTerm,shift_split,sum_mul]
    rw [sum_comm]
    unfold g
    simp_rw [mul_sum]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
    rw [mul_right_comm]
    exact congrArg (fun z' => weight s r n z * z' * phi r (branch s r n z)
      (shiftArg s a p v u)) (factor_terminal hs hm B p v a u hk b)
  · simp only [mul_one]
    rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun n => weight s r n z),weight_sum]
    have hz : liftAbs s z = phi s x (a*p) := by
      rw [show a*(p:R5 s) = ↑(a.val*p) by simp,phi_cast]
    rw [hz]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (pos ..) (head_nn
      (fun z => (hn z).trans (hu z)) k a d)) hd)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu d) (pos ..)) (pos ..)
  intro n
  apply Expands.last
  refine ⟨c,fun _ => branch s r n z,e,fun u _ => ⟨sum_nonneg fun _ _ => pos ..,?_⟩⟩
  simp only [g,he,le_refl]

/-- At the endpoint j = k no iteration remains above the projection. -/
def Bands (M : ℕ) (D : ℝ) :=
  ∀ k j : ℕ, 0 < k → k ≤ j → ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧
    (j = k → ∀ d, supFT k d ≤ U d) ∧
    ∀ w < k, ∀ s, s+w = k →
      Cover M s j w U D ∧
      (k < j → ∀ r, j ≤ s+r → s+r ≤ j+1 → Splits s r j k w U D)

theorem assembly {M : ℕ} {D : ℝ} (hd : 1 ≤ D) (h : Bands M D) : Assembly M D := by
  intro k j hk hj
  obtain ⟨U,hu,h₀,hU⟩ := h k j hk hj
  refine ⟨U,hu,fun w hw s hs => ?_⟩
  obtain ⟨hc,he⟩ := hU w hw s hs
  refine ⟨hc,fun r h₁ h₂ => ?_⟩
  rcases hj.eq_or_lt with rfl|h'
  · exact terminal hs (by omega) h₁ (h₀ rfl) hd
  exact he h' r h₁ h₂

end
end CountingV3.Projected
