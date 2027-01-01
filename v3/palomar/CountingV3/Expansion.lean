module

public import CountingV3.BlockIteration

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {M s r j k w : ℕ} {D : ℝ} {U : R5 k → ℝ}

/-- The array of positive summands before the norm is taken. -/
def prefixArray (s r k h B : ℕ) (x : ℝ) (a : R5 s) (p : ℕ) (m c : ℤ)
    (u : R5 r) (b : R5 h) :=
  ∑ v ∈ fiber r c, productTerm (join a u) (pack (0:R5 k) b) (-m*B) x (p+10^s*v)

def Splits (s r j k w : ℕ) (U : R5 k → ℝ) (D : ℝ) :=
  ∀ B, ¬5 ∣ B → ∀ x, ∀ a : R5 s, ¬5 ∣ a.val → ∀ p : ℕ, ¬5 ∣ p →
    ∀ m ∈ slice k w, ∀ c : ℤ,
    Expands (prefixArray s r k (j-k) B x a p m c)
      (D * (phi s x (a*p) * headCost j U a (lowD (s+r) k B p m)))

/-- Joint construction of the lower coefficient array and the upper
positive expansion. This quantifies over arbitrary lengths. -/
def Assembly (M : ℕ) (D : ℝ) :=
  ∀ k j : ℕ, 0 < k → k ≤ j → ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧
    ∀ w < k, ∀ s, s+w = k →
      Cover M s j w U D ∧
      ∀ r, j ≤ s+r → s+r ≤ j+1 → Splits s r j k w U D

theorem sources (data : LiftData) (hd : 1 ≤ D) (h : Assembly M D) :
    ∃ L : ℝ, 1 ≤ L ∧ Sources M L := by
  obtain ⟨C,hC,hc⟩ := iterated data
  have he : D ≤ C*D := le_mul_of_one_le_left (by positivity) hC
  refine ⟨C*D,hd.trans he,fun k j hk hj => ?_⟩
  obtain ⟨U,hu,hU⟩ := h k j hk hj
  refine ⟨U,hu,fun w hw s hs => ?_⟩
  obtain ⟨hl,hh⟩ := hU w hw s hs
  constructor
  · obtain ⟨R,t,ht,hM,ht',hr,n,A,b,ha,hb,hc'⟩ := hl
    exact ⟨R,t,ht,hM,ht',hr,n,A,b,ha,hb.trans (mul_le_mul_of_nonneg_right he
      (by positivity)),hc'⟩
  intro r h₁ h₂ B hb x a ha p hp m hm c
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  have H := hc (hh r h₁ h₂ B hb x a ha p hp m hm c)
  rw [Nat.add_sub_cancel_left] at H
  rw [extension,mix_subgroup,tailCost,Nat.add_sub_cancel_left]
  refine H.trans (le_of_eq ?_)
  unfold factorRate
  ring

theorem profiles_of_expansion (hm : 0 < M) (data : LiftData) (grid : SupGrowth)
    (hd : 1 ≤ D) (h : Assembly M D) : ∃ L : ℝ, 1 ≤ L ∧ Profiles L := by
  obtain ⟨E,he,hE⟩ := sources data hd h
  exact profiles hm data grid he hE

end
end CountingV3.Projected
