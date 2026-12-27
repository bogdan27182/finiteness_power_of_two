module

public import EvenPowerDigits.TwoBlocks
public import EvenPowerDigits.Period

@[expose] public section


/-! The last summation in Theorem 1.2. The class estimate is stated without
division so that it applies to empty classes as well. -/

namespace EvenPowerDigits

open Finset Filter

def classModulus (l : ℕ) := 4 * 5^((l+1) - (l+1)/2 - 1)

def inClass (l a : ℕ) (s : Finset ℕ) := s.filter (fun m => m % classModulus l = a)

theorem sum_classes (l : ℕ) (s : Finset ℕ) :
    (s.card : ℝ) = ∑ a ∈ range (classModulus l), ((inClass l a s).card : ℝ) := by
  have h : Set.MapsTo (fun m => m % classModulus l) (s : Set ℕ)
      (range (classModulus l) : Set ℕ) :=
    fun m _ => mem_range.mpr (Nat.mod_lt _ (by unfold classModulus; positivity))
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  rfl

noncomputable def lowerClass (l : ℕ) (τ : ℤ) (a : ℕ) :=
  inClass l a (tested l (range (l+1)) τ)

noncomputable def bothClass (height : ℕ → ℕ) (l : ℕ) (τ : ℤ) (a : ℕ) :=
  inClass l a (tested l (blocks height l) τ)

theorem both_subset (height : ℕ → ℕ) (l : ℕ) (τ : ℤ) (a : ℕ) :
    bothClass height l τ a ⊆ lowerClass l τ a := by
  classical
  intro m hm
  obtain ⟨hm,ha⟩ := mem_filter.mp hm
  obtain ⟨hw,hd⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, fun i hi => hd i (mem_union_left _ hi)⟩, ha⟩

/-- The uniform class saving in Theorem 1.2, with no counting conclusion built in. -/
def ClassSaving (height : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    (2.007:ℝ)^(height (l+1)) * (bothClass height l τ a).card ≤
      C * (lowerClass l τ a).card

theorem blocks_of_saving {height : ℕ → ℕ}
    (hu : UniformEstimate (fun l => range (l+1)) 2.500012)
    (hs : ClassSaving height) : BlockEstimate height := by
  obtain ⟨A,hA,hU⟩ := hu
  obtain ⟨C,hC,hS⟩ := hs
  refine ⟨C*A, by positivity, ?_⟩
  filter_upwards [hU,hS] with l hl hcl
  intro τ
  let G := (2.007:ℝ)^(height (l+1))
  have hs' : G * (tested l (blocks height l) τ).card ≤ C * (tested l (range (l+1)) τ).card := by
    rw [sum_classes l (tested l (blocks height l) τ), sum_classes l (tested l (range (l+1)) τ),
      mul_sum, mul_sum]
    exact sum_le_sum (fun a ha => hcl τ a (mem_range.mp ha))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine hs'.trans ((mul_le_mul_of_nonneg_left (hl τ) hC.le).trans ?_)
  rw [← mul_assoc, pow_succ]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (by norm_num)) (by positivity)

/-- A positive test majorizes the count through its sum over the lower class. -/
theorem positive_test_bound {A B : Finset ℕ} (hBA : B ⊆ A)
    {P : ℕ → ℝ} {M : ℝ} (hpos : ∀ m ∈ A, 0 ≤ P m) (hgood : ∀ m ∈ B, M ≤ P m) :
    M * B.card ≤ ∑ m ∈ A, P m := by
  calc
    _ = ∑ _m ∈ B, M := by simp [mul_comm]
    _ ≤ ∑ m ∈ B, P m := sum_le_sum hgood
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hBA (fun m hm _ => hpos m hm)

end EvenPowerDigits
