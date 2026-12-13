import EvenPowerDigits
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace EvenPowerDigits.Statements

noncomputable section

open Finset Filter
open scoped Pointwise Classical

/-- Theorem 1.2 expressed directly in J and in the digits of a single
least nonnegative residue, even when the shift is larger than the power. -/
def w (J : ℕ) := J / 2
def s (J : ℕ) := J - w J
def b (J : ℕ) := 2*s J + w J
def h (J : ℕ) := 3*w J / 50
def N (J : ℕ) := 5^(J-1)

def residue (J : ℕ) (τ : ℤ) (m : ℕ) := (((2:ℤ)^m - τ) % 10^b J).toNat

def suffix (J : ℕ) (τ : ℤ) :=
  (Ico (N J) (5*N J)).filter fun m => ∀ i < J, digit (residue J τ m) i < 5

def both (J : ℕ) (τ : ℤ) :=
  (suffix J τ).filter fun m => ∀ i, b J - 2*h J - 1 ≤ i → i < b J →
    digit (residue J τ m) i < 5

def restrict (J a : ℕ) (S : Finset ℕ) :=
  S.filter (fun m => m ≡ a [MOD 4*5^(s J - 1)])

def α : ℝ := Real.logb 5 2.500012 - 3/100 * Real.logb 5 2.007

theorem residue_range (J : ℕ) (τ : ℤ) (m : ℕ) :
    residue J τ m < 10^b J ∧ (residue J τ m:ℤ) ≡ 2^m - τ [ZMOD 10^b J] := by
  refine ⟨?_,ending_congr _ _⟩
  have ht := Int.emod_lt_of_pos ((2:ℤ)^m - τ) (by positivity : 0 < (10:ℤ)^b J)
  rw [← ending_cast] at ht
  exact_mod_cast ht

theorem digit_iff {J i : ℕ} (τ : ℤ) (m : ℕ) (hi : i < b J) :
    digit (residue J τ m) i < 5 ↔ ((2:ℤ)^m-τ) / 10^i % 10 < 5 := by
  rw [← digit_congr hi (residue_range J τ m).2,digit]
  norm_cast

theorem suffix_eq (l : ℕ) (τ : ℤ) :
    suffix (l+1) τ = tested l (range (l+1)) τ := by
  ext m
  rw [suffix,tested,window,N, Nat.add_sub_cancel,pow_succ',mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  unfold passes
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  exact digit_iff _ _ (by unfold b s w; omega)

theorem both_eq (l : ℕ) (τ : ℤ) :
    both (l+1) τ = tested l (blocks fullHeight l) τ := by
  ext m
  rw [both,suffix_eq,tested,tested,mem_filter,mem_filter,mem_filter]
  have hi (i : ℕ) (hu : i < b (l+1)) := digit_iff τ m hu
  rw [and_assoc]
  refine and_congr_right fun _ => ?_
  unfold passes blocks
  simp only [mem_union,mem_Ico,← Nat.sub_sub]
  change ((∀ i ∈ range (l+1), _) ∧ _) ↔
    ∀ i, i ∈ range (l+1) ∨ b (l+1)-2*h (l+1)-1 ≤ i ∧ i < b (l+1) → _
  constructor
  · rintro ⟨ha,hb⟩ i (h|⟨hl,hu⟩)
    · exact ha i h
    exact (hi i hu).mp (hb i hl hu)
  intro ha
  exact ⟨fun i h => ha i (.inl h),fun i hl hu => (hi i hu).mpr (ha i (.inr ⟨hl,hu⟩))⟩

theorem restrict_eq (l a : ℕ) (S : Finset ℕ) :
    restrict (l+1) a S = inClass l (a % classModulus l) S := rfl

theorem α_eq : α = blockExponent (3/100) := rfl

theorem α_lt : α < 0.55635 := two_blocks.2

theorem two_blocks_exact_of (hh : TwoBlockBounds) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ τ : ℤ,
      1/4294967296 * (N J:ℝ)^(0.56932:ℝ) ≤ (suffix J τ).card ∧
      ((both J τ).card:ℝ) ≤ D * (N J:ℝ)^α ∧
      ∀ a : ℕ, (restrict J a (suffix J τ)).Nonempty →
        ((restrict J a (both J τ)).card:ℝ) / (restrict J a (suffix J τ)).card ≤
          C * (1 / (2.007:ℝ)^h J) ∧
        C * (1 / (2.007:ℝ)^h J) ≤ C * 2.007 * (N J:ℝ)^(-0.01298:ℝ) := by
  obtain ⟨C,D,hC,hD,hU⟩ := hh
  obtain ⟨L,hL⟩ := eventually_atTop.1 hU
  refine ⟨C,D,hC,hD,L+1,by omega,?_⟩
  rintro (_|l) hj τ
  · omega
  rw [both_eq,suffix_eq,N,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat]
  have hr := hL l (by omega) τ
  refine ⟨hr.1,hr.2.1,?_⟩
  intro a
  rw [restrict_eq,restrict_eq]
  exact hr.2.2 _ (Nat.mod_lt _ (by unfold classModulus; positivity))

theorem two_blocks_exact :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ τ : ℤ,
      1/4294967296 * (N J:ℝ)^(0.56932:ℝ) ≤ (suffix J τ).card ∧
      ((both J τ).card:ℝ) ≤ D * (N J:ℝ)^α ∧
      ∀ a : ℕ, (restrict J a (suffix J τ)).Nonempty →
        ((restrict J a (both J τ)).card:ℝ) / (restrict J a (suffix J τ)).card ≤
          C * (1 / (2.007:ℝ)^h J) ∧
        C * (1 / (2.007:ℝ)^h J) ≤ C * 2.007 * (N J:ℝ)^(-0.01298:ℝ) :=
  two_blocks_exact_of two_blocks.1

/-- The gap may vanish at very small scales. The tests never overlap. -/
theorem geometry {J : ℕ} (hj : 1 ≤ J) :
    J ≤ b J - 2*h J - 1 ∧
    (blocks fullHeight (J-1)).card = J + (2*h J + 1) ∧
    |2*(h J:ℝ)+1-0.06*J| ≤ 1.02 ∧ |((b J-1:ℕ):ℝ)-3/2*J| ≤ 1 := by
  have hh : J+(2*h J+1) ≤ b J := by unfold b s h w; omega
  refine ⟨by omega,?_,?_,?_⟩
  · unfold blocks
    rw [Nat.sub_add_cancel hj]
    change (range J ∪ Ico (b J - (2*h J+1)) (b J)).card = _
    have hd : Disjoint (range J) (Ico (b J - (2*h J+1)) (b J)) := by
      rw [disjoint_left]
      simp only [mem_range,mem_Ico]
      omega
    rw [card_union_of_disjoint hd,card_range,Nat.card_Ico]
    omega
  · have hl : 3*J ≤ 100*h J + 101 := by unfold h w; omega
    have hu : 100*h J ≤ 3*J := by unfold h w; omega
    have hl' : 3*(J:ℝ) ≤ 100*h J + 101 := by exact_mod_cast hl
    have hu' : 100*(h J:ℝ) ≤ 3*J := by exact_mod_cast hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hl : 3*J ≤ 2*(b J - 1) + 2 := by unfold b s w; omega
  have hu : 2*(b J - 1) ≤ 3*J := by unfold b s w; omega
  have hl' : 3*(J:ℝ) ≤ 2*((b J - 1 : ℕ):ℝ) + 2 := by exact_mod_cast hl
  have hu' : 2*((b J - 1 : ℕ):ℝ) ≤ 3*J := by exact_mod_cast hu
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end EvenPowerDigits.Statements
