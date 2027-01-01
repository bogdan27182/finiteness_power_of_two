module

public import EvenPowerDigits.Rates

@[expose] public section


/-! Lower bound after excluding multiples of five.
The residue class of every admissible ending has a representative in the
specific window starting at 5^l. -/

namespace EvenPowerDigits

open Finset

theorem realize_congr (l : ℕ) {z : ℤ} (h2 : (2:ℤ)^(l+1) ∣ z) (h5 : ¬5 ∣ z) :
    ∃ m ∈ window l, (2:ℤ)^m ≡ z [ZMOD 10^(l+1)] := by
  let W := ending (l+1) z
  have hw : W < 10^(l+1) := by
    have h := Int.emod_lt_of_pos z (by positivity : 0 < (10:ℤ)^(l+1))
    rw [← ending_cast] at h
    exact_mod_cast h
  have hW := ending_congr (l+1) z
  have hw2 := (hW.of_dvd (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 10) (l+1))).dvd_iff.mpr h2
  have hw5 : ¬(5:ℤ) ∣ (W:ℤ) := by
    have hd : (5:ℤ) ∣ 10^(l+1) :=
      (by decide : (5:ℤ) ∣ 10).trans (dvd_pow_self _ (Nat.succ_ne_zero _))
    exact mt (hW.of_dvd hd).dvd_iff.mp h5
  obtain ⟨i,hi,_⟩ := (ending_iff l W hw).mpr ⟨by exact_mod_cast hw2, by exact_mod_cast hw5⟩
  let a := l+1+i.val
  let m := 5^l + (a+3*5^l) % (4*5^l)
  have hlo : l+1 ≤ 5^l := Nat.lt_pow_self (by decide)
  have hm : m ∈ window l := by
    apply mem_Ico.mpr
    dsimp [m]
    have := Nat.mod_lt (a+3*5^l) (by positivity : 0 < 4*5^l)
    rw [pow_succ]
    omega
  have hp : m ≡ a [MOD 4*5^l] := by
    refine ((Nat.mod_modEq _ _).add_left (5^l)).trans ?_
    rw [show 5^l+(a+3*5^l) = (4*5^l)*1+a by ring]
    exact Nat.ModEq.modulus_mul_add
  have hw' : 2^m ≡ W [MOD 10^(l+1)] := by
    have hh := (endings l m a (hlo.trans (mem_Ico.mp hm).1) (Nat.le_add_right _ _)).mpr hp
    exact hh.trans (hi.trans (Nat.mod_eq_of_lt hw).symm)
  refine ⟨m, hm, Int.ModEq.trans ?_ hW⟩
  exact_mod_cast (Int.natCast_modEq_iff.mpr hw')

theorem choose_unit (τ : ℤ) :
    ∃ a : ℕ, a < 5 ∧ 2 ∣ -τ - (a:ℤ) ∧ ¬ 5 ∣ τ + a := by
  by_cases h : 2 ∣ τ
  · by_cases h5 : 5 ∣ τ
    · exact ⟨2, by decide, by omega, by omega⟩
    · exact ⟨0, by decide, by omega, by omega⟩
  · by_cases h5 : 5 ∣ τ+1
    · exact ⟨3, by decide, by omega, by omega⟩
    · exact ⟨1, by decide, by omega, by omega⟩

/-- Keeping a single admissible units digit already gives an entire
fiber of shorter words. -/
theorem fiber_le_tested (l : ℕ) (τ : ℤ) :
    ∃ u : ℤ, (fiber l u).card ≤ (tested l (range (l+1)) τ).card := by
  classical
  obtain ⟨a,ha,h2,h5⟩ := choose_unit τ
  obtain ⟨u,hu⟩ := parent_exists l (-τ) a h2
  refine ⟨u, card_le_card_of_surjOn
    (fun m => ending (l+1) ((2:ℤ)^m-τ) / 10) ?_⟩
  intro X hx
  obtain ⟨hx, hd⟩ := mem_filter.mp hx
  let W := 10 * X + a
  have hw : W ∈ words (l+1) := by
    rw [mem_words_succ]
    dsimp [W]
    rw [Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt (by omega : a < 10), add_zero]
    exact ⟨by omega, hx⟩
  have ht : (2:ℤ)^(l+1) ∣ (W:ℤ) + τ := by
    obtain ⟨y,hy⟩ := hd
    obtain ⟨z,hz⟩ := hu
    refine ⟨5*y+2*z, ?_⟩
    dsimp [W]
    linear_combination 10*hy + hz
  have h5' : ¬ (5:ℤ) ∣ (W:ℤ) + τ := by
    dsimp [W]
    omega
  obtain ⟨m,hm,hc⟩ := realize_congr l ht h5'
  have hc' : (2:ℤ)^m - τ ≡ (W:ℤ) [ZMOD 10^(l+1)] := by simpa using hc.sub_right τ
  refine ⟨m, mem_filter.mpr ⟨hm, ?_⟩, ?_⟩
  · intro i hi
    rw [digit_congr (mem_range.mp hi) hc']
    exact (passes_nat _ _).mpr (mem_filter.mp hw).2 i hi
  · have hl : W < 10^(l+1) := mem_range.mp (mem_filter.mp hw).1
    have hcast : 0 ≤ (W:ℤ) := by omega
    have he : ending (l+1) ((2:ℤ)^m - τ) = W := by
      unfold ending
      rw [show ((2:ℤ)^m-τ) % 10^(l+1) = W % (10:ℤ)^(l+1) from hc',
        Int.emod_eq_of_lt hcast (by exact_mod_cast hl), Int.toNat_natCast]
    dsimp only
    rw [he]
    change (10*X+a)/10 = X
    omega

/-- Equation (4) with explicit constants uniform in the integer shift. -/
theorem period_bounds_of_check {v : ℕ → ℕ}
    (hc : Certificate.allRows (Certificate.test v 524288 314573 2499988 2500012 1000000)
      20 0 = true) (l : ℕ) (τ : ℤ) :
    (1 / 4294967296 : ℝ) * 2.499988^l ≤ ((tested l (range (l+1)) τ).card : ℝ) ∧
    ((tested l (range (l+1)) τ).card : ℝ) ≤ 4294967296 * 2.500012^(l+1) := by
  obtain ⟨u,hu⟩ := fiber_le_tested l τ
  have hlo := (Certificate.uniform_words_of_check hc l u).1
  have hhi := (Certificate.uniform_words_of_check hc (l+1) (-τ)).2
  rw [f_eq_card] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo.trans (by exact_mod_cast hu), (show ((tested l (range (l+1)) τ).card : ℝ) ≤
    ((fiber (l+1) (-τ)).card : ℝ) by exact_mod_cast tested_le_fiber l τ).trans hhi⟩

end EvenPowerDigits
