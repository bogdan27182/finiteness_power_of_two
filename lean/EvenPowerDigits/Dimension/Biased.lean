import EvenPowerDigits.Dimension.Law

/-! The biased example in Section 5. The distribution is the same Borel
pushforward as before, with probabilities 3/4 and 1/4 on the two digits. -/

namespace EvenPowerDigits.Dim

open Finset MeasureTheory Real Filter
open scoped ENNReal Topology

theorem System.words_inj (S : System) (hc : S.D ⊆ range S.P) (n : ℕ) :
    Set.InjOn (fun x : ℕ => (x:Level S.p (S.e*n))) ↑(S.words n) := by
  induction n with
  | zero =>
    simp [System.words,language]
  | succ n ih =>
    rw [Nat.add_comm n 1,Nat.mul_add]
    intro x hx y hy he
    have low (z : ℕ) (hz : z ∈ S.words (1+n)) :
        z % S.base < S.P ∧ z / S.base ∈ S.words n := by
      obtain ⟨hl,hh⟩ := (language_split S.base_pos S.D 1 n z).mp hz
      rw [language_one (b := S.base) S.digits, pow_one] at hl
      rw [pow_one] at hh
      exact ⟨mem_range.mp (hc hl),hh⟩
    obtain ⟨hx₀,hx₁⟩ := low x hx
    obtain ⟨hy₀,hy₁⟩ := low y hy
    have he' : (x:Level S.p (S.e*1+S.e*n)) = y := he
    have hv := congrArg (proj (S.e*1)) he'
    rw [proj_nat (Nat.le_add_right _ _),proj_nat (Nat.le_add_right _ _),Nat.mul_one,
      ZMod.natCast_eq_natCast_iff] at hv
    have hv' : x % S.base = y % S.base := by
      refine Nat.ModEq.eq_of_lt_of_lt ?_ hx₀ hy₀
      have hd : S.P ∣ S.base := dvd_mul_right _ _
      rw [Nat.ModEq,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd]
      exact hv
    have h₁ : x / S.base = y / S.base := by
      apply ih hx₁ hy₁
      apply S.tails_equal (n := 1) (w := x % S.base)
      simp only [pow_one]
      rw [Nat.mod_add_div,hv',Nat.mod_add_div]
      exact he'
    exact (Nat.mod_add_div _ _).symm.trans (by rw [hv',h₁,Nat.mod_add_div])

namespace Biased

noncomputable section

def exampleSystem : System where
  p := 2
  prime := Nat.prime_two
  e := 1
  exponent := by decide
  c := 3
  extra := by decide
  unit := by decide
  D := {0,1}
  digits := by decide
  many := by decide

abbrev B := exampleSystem

def zeroDigit : B.D := ⟨0,by decide⟩
def oneDigit : B.D := ⟨1,by decide⟩

def weights : Measure B.D :=
  (ENNReal.ofReal (3/4)) • Measure.dirac zeroDigit +
  (ENNReal.ofReal (1/4)) • Measure.dirac oneDigit

instance : IsProbabilityMeasure weights := by
  constructor
  rw [weights,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,
    measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem at_zero : weights.real {zeroDigit} = 3/4 := by
  have hh : oneDigit ≠ zeroDigit := by decide
  norm_num [weights,Measure.real_def,hh]

theorem at_one : weights.real {oneDigit} = 1/4 := by
  have hh : zeroDigit ≠ oneDigit := by decide
  norm_num [weights,Measure.real_def,hh]

theorem at_digit (d : B.D) : weights.real {d} ≤ 3/4 := by
  have hh : ∀ i : B.D, i = zeroDigit ∨ i = oneDigit := by decide
  rcases hh d with rfl|rfl
  · exact at_zero.le
  rw [at_one]
  norm_num

def residue (t : ℕ) (w : Fin t → B.D) := (↑(value B.base w) : Level B.p t)

theorem bijective (t : ℕ) : Function.Bijective (residue t) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,?_⟩
  · intro v w he
    have hm (w : Fin t → B.D) : value B.base w ∈ B.words t := by
      rw [System.words,← value_words B.base_pos B.digits]
      exact mem_image_of_mem _ (mem_univ w)
    have h := B.words_inj (by decide) t
    rw [show B.e = 1 from rfl,one_mul] at h
    exact B.value_injective t (h (hm v) (hm w) he)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card]
  rw [show B.D.card = B.p by decide]

theorem weight_word (t : ℕ) (w : Fin t → B.D) :
    (B.law weights).real (ball t (residue t w)) = ∏ i : Fin t, weights.real {w i} := by
  rw [System.law_ball]
  change (∑ v : Fin t → B.D, if residue t v = residue t w then _ else _) = _
  simp [(bijective t).injective.eq_iff]

def maxBiased (t : ℕ) :=
  univ.sup' univ_nonempty (fun x : Level B.p t => (B.law weights).real (ball t x))

theorem biased_mass (t : ℕ) : maxBiased t = (3/4:ℝ)^t := by
  unfold maxBiased
  apply le_antisymm
  · apply sup'_le
    intro x _
    obtain ⟨w,rfl⟩ := (bijective t).surjective x
    rw [weight_word]
    simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s := univ) (f := fun i : Fin t => weights.real {w i})
      (g := fun _ => (3/4:ℝ)) (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => at_digit _)
  let w : Fin t → B.D := fun _ => zeroDigit
  refine le_trans ?_ (le_sup' _ (mem_univ (residue t w)))
  rw [weight_word]
  simp only [w,at_zero,prod_const,card_univ,Fintype.card_fin,le_refl]

theorem biased_dimension :
    Tendsto (fun t : ℕ => -logb 2 (maxBiased t) / t) atTop (𝓝 (logb 2 (4/3))) ∧
      logb 2 (4/3) < 1 := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [biased_mass,logb_pow,show (4/3:ℝ) = (3/4:ℝ)⁻¹ by norm_num,logb_inv]
    field_simp
  rw [logb_lt_iff_lt_rpow (by norm_num) (by norm_num),rpow_one]
  norm_num

end
end Biased
end EvenPowerDigits.Dim
