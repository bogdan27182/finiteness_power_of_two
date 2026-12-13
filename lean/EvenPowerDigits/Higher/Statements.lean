import EvenPowerDigits.Higher.Results

namespace EvenPowerDigits.Higher

open Finset Lift
open scoped Classical

variable {s w b q h r a m : ℕ} {τ z : ℤ}

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem unit_part (hz : z ≠ 0) : ∃ U : ℤ, z = 5^(padicValInt 5 z) * U ∧ ¬5 ∣ U := by
  obtain ⟨U,hu⟩ := padicValInt_dvd (p := 5) z
  refine ⟨U,hu,?_⟩
  rintro ⟨v,hv⟩
  have hd : (5:ℤ)^(padicValInt 5 z+1) ∣ z :=
    ⟨v,hu.trans (by rw [hv,pow_succ,mul_assoc]; rfl)⟩
  have ht := ((padicValInt_dvd_iff (p := 5) _ _).mp hd).resolve_left hz
  omega

/-- Lemma 4.2 with the valuation and a maximizing frequency. -/
theorem Affine.completion_max (A : Affine s w m τ) (hw : 1 ≤ w) (hws : w ≤ s)
    (hm : 2*s+w ≤ m) (hb : b ≤ 2*s+w) (hz : z ≠ 0)
    (he : b-padicValInt 5 z = 2*s+q) (hq : 1 ≤ q) :
    ∃ (A' : ℤ) (B : ℕ), ¬5 ∣ A' ∧ B < 5^w ∧
      (∀ B' : ℤ, ‖Wsum w A.v A' B' q‖ ≤ ‖Wsum w A.v A' B q‖) ∧
      ‖∑ n ∈ segment s w m (5^w) τ, phaseAt b z n‖ ≤
        81*w * ‖Wsum w A.v A' B q‖ := by
  obtain ⟨U,hU,hu⟩ := unit_part hz
  obtain ⟨K,L,hK,_,hk⟩ := A.complete (v := padicValInt 5 z) (b := b-2*s)
    hw hws hm le_rfl (by omega) (by omega) hu
  rw [show 2*s+(b-2*s)=b by omega,← hU, show b-2*s-padicValInt 5 z = q by omega] at hk
  obtain ⟨B,hB,hmax⟩ := choose_frequency w A.v q K
  exact ⟨K,B,hK,hB,hmax,hk.trans (mul_le_mul_of_nonneg_left (hmax L) (by positivity))⟩

/-- The residue v is fixed for the class before b and z are chosen. -/
theorem class_completion (hw : 1 ≤ w) (hws : w ≤ s)
    (hn : (suffixClass s w τ a).Nonempty) :
    ∃ v : ℕ, v < 2^w ∧ ((suffixClass s w τ a).card:ℤ) = f w v ∧
      ∀ (b q : ℕ) (z : ℤ), b ≤ 2*s+w → z ≠ 0 → b-padicValInt 5 z = 2*s+q → 1 ≤ q →
      ∃ (A' : ℤ) (B : ℕ), ¬5 ∣ A' ∧ B < 5^w ∧
        (∀ B' : ℤ, ‖Wsum w v A' B' q‖ ≤ ‖Wsum w v A' B q‖) ∧
        ‖∑ n ∈ suffixClass s w τ a, phaseAt b z n‖ ≤ 81*w * ‖Wsum w v A' B q‖ := by
  obtain ⟨m,hm,_,_,_,he⟩ := suffix_segment hw hws hn
  rw [he] at hn ⊢
  obtain ⟨A⟩ := affine_exists hw hws (by omega : s+w ≤ m)
    (low_of_nonempty hw hws (by omega) hn)
  exact ⟨A.v,A.hv,A.card hw,fun _ _ _ => A.completion_max hw hws hm⟩

def entries (x : Tuple r h) : Multiset (Fin h) := univ.val.map x

theorem multiplicity (x : Tuple r h) (i : Fin h) :
    (entries x).count i = occurrences x i := by
  rw [entries,Multiset.count_map,occurrences,Finset.card,Finset.filter_val]
  simp only [@eq_comm _ i]

theorem same_entries (p : Pair r h) :
    Same p ↔ entries p.1 = entries p.2 := by
  rw [Multiset.ext]
  simp only [Same,multiplicity]

theorem moment_diagonal (r : ℕ) (hh : 0 < h) :
    (h:ℝ)^(2*r)*d r h =
      ((univ.filter fun p : Pair r h => entries p.1 = entries p.2).card:ℝ) := by
  have he : diagonal r h = univ.filter (fun p : Pair r h => entries p.1 = entries p.2) :=
    filter_congr fun p _ => same_entries p
  rw [d,he]
  field_simp

theorem dyadic_ratio {X : ℝ} (hx : 1 ≤ X) (hs : 1 ≤ s)
    (hj : s+w = ⌊Real.logb 5 X⌋₊) :
    5*(5:ℝ)^w/4 ≤ X/period s ∧ X/period s < 25*(5:ℝ)^w/4 := by
  have hp : 0 < X := by linarith
  have h₀ : (5:ℝ)^(s+w) ≤ X := by
    rw [hj,← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hp).mp
      (Nat.floor_le (Real.logb_nonneg (by norm_num) hx))
  have h₁ : X < (5:ℝ)^(s+w+1) := by
    rw [hj,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) hp).mp (Nat.lt_floor_add_one _)
  have he : s+w = (s-1)+w+1 := by omega
  rw [he,pow_succ,pow_add] at h₀
  rw [he,pow_succ,pow_succ,pow_add] at h₁
  rw [period]
  push_cast
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem dyadic_card {X : ℝ} (hx : 1 ≤ X) (hw : 1 ≤ w) (hws : w ≤ s)
    (hj : s+w = ⌊Real.logb 5 X⌋₊) (hn : (dyadicClass X s w τ a).Nonempty) :
    ∃ v : ℕ, v < 2^w ∧ f w v ≤ ((dyadicClass X s w τ a).card:ℤ) ∧
      ((dyadicClass X s w τ a).card:ℤ) ≤ 7*f w v := by
  obtain ⟨m,T,hm,hl,hu,he⟩ := dyadic_segment hx hw hws hj hn
  rw [he] at hn ⊢
  have hlo := low_of_nonempty hw hws (by omega : s+w ≤ m) hn
  obtain ⟨A⟩ := affine_exists hw hws (by omega : s+w ≤ m) hlo
  have ht := (repeated_segments hw hws hm hlo (fun _ => 0) (R := 0) le_rfl
    (by intros; simp) 7 hu).1
  refine ⟨A.v,A.hv,?_⟩
  rw [← A.card hw]
  exact_mod_cast And.intro (card_le_card (segment_mono hl)) ht

/-- The first unequal multiplicity gives the exact 5-adic valuation. -/
theorem off_diagonal {p : Pair r h} (hr : r ≤ 4) (hp : entries p.1 ≠ entries p.2) :
    ∃ i : Fin h, (∀ j < i, diff p j = 0) ∧ 1 ≤ |diff p i| ∧ |diff p i| ≤ 4 ∧
      F p ≠ 0 ∧ padicValInt 5 (F p) = i.val := by
  obtain ⟨i,U,hi,hl,hf,hu⟩ := first_difference hr (mt (same_entries p).mp hp)
  have he : F p ≠ 0 := hf.symm ▸ mul_ne_zero (by positivity) (show U ≠ 0 by omega)
  have hdiv : (5:ℤ)^i.val ∣ F p := ⟨U,hf⟩
  have hn : ¬ (5:ℤ)^(i.val+1) ∣ F p := by
    rw [hf,pow_succ]
    exact fun h => hu ((mul_dvd_mul_iff_left (by positivity : (5:ℤ)^i.val ≠ 0)).mp h)
  have ht := occurrences_le p.1 i
  have ht' := occurrences_le p.2 i
  have h₁ := ((padicValInt_dvd_iff (p := 5) _ _).mp hdiv).resolve_left he
  have h₂ : ¬ i.val+1 ≤ padicValInt 5 (F p) :=
    fun ht => hn ((padicValInt_dvd_iff (p := 5) _ _).mpr (.inr ht))
  refine ⟨i,hl,?_,?_,he,by omega⟩
  · exact Int.add_one_le_of_lt (abs_pos.mpr hi)
  rw [abs_le]
  unfold diff
  omega

end EvenPowerDigits.Higher
