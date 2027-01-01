module

public import CountingV3.Counting
public import EvenPowerDigits.WordSplit

@[expose] public section


/-! The finite reciprocal sum and the two uses of the transfer estimate. -/
namespace CountingV3
noncomputable section
open Real Filter Finset EvenPowerDigits
open scoped Classical

abbrev Units5 (s : ℕ) := (ZMod (5^s))ˣ

def lowerWords (s J₀ : ℕ) : Finset ℕ :=
  ((fiber s (-(J₀:ℤ))).image fun v => J₀ + v).filter fun w => ¬ 5 ∣ w

theorem lower_count : ∃ C : ℝ, 0 < C ∧ ∀ s J₀ : ℕ,
    ((lowerWords s J₀).card : ℝ) ≤ C * 2.500001^s := by
  obtain ⟨C,hC,h⟩ := carry_bound
  refine ⟨C,hC,fun s J₀ => le_trans ?_ (h s (-(J₀:ℤ)))⟩
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)

def upperCarry (s W : ℕ) : ℤ :=
  (upper_residue s s 0).choose W

def transform (s : ℕ) (c : ℤ) (ξ : ZMod (5^s)) : ℂ :=
  ∑ V ∈ fiber s c, e ((ξ.val:ℝ) * V / 10^s)

def reciprocal (s l J : ℕ) (C : Units5 s) : ℝ :=
  (∑ h ∈ Ico 1 (5^l : ℕ), ∑ W ∈ lowerWords s (J % 10^s),
    ‖transform s (upperCarry s W - ↑(J / 10^s)) ((C.val * h) * (W : ZMod (5^s))⁻¹)‖) /
      (5:ℝ)^l

theorem reciprocal_nonneg (s l J : ℕ) (C : Units5 s) : 0 ≤ reciprocal s l J C := by
  unfold reciprocal
  positivity

def freqSum (p X : ℝ) (T : Finset ℕ) :=
  reciprocal (t p X) (L p X) (shift T)

/-- Proposition 2.3. The permutation of coefficients is independent of the
starting point, the multiplier and the mask. Only this property of Cₜ/a is needed. -/
def Transfer (p : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∃ perm : Units5 (t p X) ≃ Units5 (t p X),
    ∀ T ⊆ range (2*t p X), ∀ u : Units5 (t p X), ∀ a m : ℕ, ∀ b : ℤ,
    1 ≤ a → ¬ 5 ∣ a → ¬ 5 ∣ m → (a : ZMod (5^t p X)) = u.val →
    ((hits (2*t p X) X a m b T).card : ℝ) ≤
      A * ((t p X:ℝ) + mainTerm p X + freqSum p X T (perm u))

def UniformSum : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ T ⊆ range (2*t 3.82255 X),
    ∀ C, freqSum 3.82255 X T C ≤ D * R 3.82255 ^ L 3.82255 X

def AveragedSum (p σ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, ∀ T ⊆ range (2*t p X),
    (∑ C, freqSum p X T C ^ q) ≤
      D * Fintype.card (Units5 (t p X)) * ((σ:ℝ)^t p X)^q

theorem combine {p e X A B D : ℝ} (hp : 3 ≤ p) (hp' : p ≤ 4)
    (he : 0 ≤ e) (h : log (R p) < (2*p-1)*e*log 5) (hx : 1 ≤ X)
    (ha : 0 < A) (hd : 0 < D) (hb : B ≤ D * R p ^ L p X) :
    A*((t p X : ℝ) + mainTerm p X + B) ≤ A*(5+D) * X^e := by
  calc
    _ ≤ A*(5+D) * R p ^ L p X := by
      rw [mul_assoc A (5+D)]
      apply mul_le_mul_of_nonneg_left _ ha.le
      linarith only [block_cost hp hp' X, log_mass hp X, hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (R_le hp he h hx) (by positivity)

theorem patterns_of_transfer (ht : Transfer 3.82255) (hs : UniformSum) : PatternBound := by
  obtain ⟨A,hA,h⟩ := ht
  obtain ⟨D,hD,g⟩ := hs
  refine ⟨A*(5+D),by positivity,?_⟩
  filter_upwards [h,g,eventually_ge_atTop (1:ℝ)] with X hh hg hx
  obtain ⟨perm,hperm⟩ := hh
  intro T hT
  exact (hperm T hT 1 1 1 0 (by decide) (by decide) (by decide) (by simp)).trans
    (combine (by norm_num) (by norm_num) (by norm_num) exponent_individual hx hA hD
      (hg T hT (perm 1)))

/-- Literal decimal digits and real cutoffs. The analytic hypotheses are explicit. -/
theorem counting (ht : Transfer 3.82255) (hs : UniformSum) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) :=
  counting_of_patterns (patterns_of_transfer ht hs) K

theorem markov {α : Type} [Fintype α] (f : α → ℝ) {a : ℝ} (ha : 0 < a)
    (hf : ∀ i, 0 ≤ f i) :
    ((univ.filter fun i => a < f i).card : ℝ) * a^q ≤ ∑ i, f i ^ q := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun i => f i ^ q) fun i hi =>
    Real.rpow_le_rpow ha.le (mem_filter.mp hi).2.le (by norm_num [q])) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
    Real.rpow_nonneg (hf i) _

/-- Exceptional sets depend only on X and the mask, before choosing a, m or b. -/
def MostSteps (p e η : ℝ) : Prop :=
  ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ X : ℝ in atTop,
    ∀ T ⊆ range (2*t p X), ∃ bad : Finset (Units5 (t p X)),
    (bad.card : ℝ) ≤ D * Fintype.card (Units5 (t p X)) * η ^ L p X ∧
    ∀ u ∉ bad, ∀ a m : ℕ, ∀ b : ℤ, 1 ≤ a → ¬ 5 ∣ a → ¬ 5 ∣ m →
    (a : ZMod (5^t p X)) = u.val →
    ((hits (2*t p X) X a m b T).card : ℝ) ≤ A * X ^ (e:ℝ)

theorem most_steps {p e σ η : ℝ} (hp : 3 ≤ p) (hp' : p ≤ 4) (he : 0 ≤ e)
    (hex : log (R p) < (2*p-1)*e*log 5)
    (rate : ∀ X, (σ ^ t p X) ^ q ≤ η ^ L p X * (R p ^ L p X) ^ q)
    (ht : Transfer p) (hm : AveragedSum p σ) : MostSteps p e η := by
  obtain ⟨A,hA,h⟩ := ht
  obtain ⟨D,hD,g⟩ := hm
  refine ⟨A*(5+1),D,by positivity,hD,?_⟩
  filter_upwards [h,g,eventually_ge_atTop (1:ℝ)] with X hh hg hx
  obtain ⟨perm,hperm⟩ := hh
  intro T hT
  let B := R p ^ L p X
  have hb : 0 < B := pow_pos (posR _) _
  let f := fun u => freqSum p X T (perm u)
  refine ⟨univ.filter fun u => B < f u,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hb q)).mp
    refine (markov f hb (fun _ => reciprocal_nonneg _ _ _ _)).trans ?_
    rw [show (∑ u, f u ^ q) = ∑ C, freqSum p X T C ^ q from
      Equiv.sum_comp perm (fun C => freqSum p X T C ^ q)]
    rw [mul_assoc (_ * _) _ (B^q)]
    exact (hg T hT).trans (mul_le_mul_of_nonneg_left (rate X) (by positivity))
  · intro u hu a m b ha ha' hm' hc
    have hu' : f u ≤ B := le_of_not_gt fun h' => hu (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have h₁ : f u ≤ 1 * B := by rwa [one_mul]
    refine (hperm T hT u a m b ha ha' hm' hc).trans ?_
    exact combine hp hp' he hex hx hA (by norm_num : (0:ℝ) < 1) h₁

end
end CountingV3
