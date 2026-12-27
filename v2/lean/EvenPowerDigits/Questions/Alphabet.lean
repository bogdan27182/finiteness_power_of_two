import EvenPowerDigits.Search.Runs
import EvenPowerDigits.Search.Stride
import Mathlib.NumberTheory.Padics.RingHoms

/-! The alphabet {1,2}. One exponent class survives at each depth,
and these classes give a unique 5-adic parameter. -/

namespace EvenPowerDigits.Questions

open Lift Search

variable {i j k e u v m : ℕ}

def survives (j e : ℕ) :=
  ∀ i < j+1, digit (R (j+1) e) i = 1 ∨ digit (R (j+1) e) i = 2

theorem same_digit {x y : ℕ} (hi : i < j) (h : x ≡ y [MOD 10^j]) :
    digit x i = digit y i := by
  have he := h.of_dvd (show 10^i*10 ∣ 10^j by rw [← pow_succ]; exact pow_dvd_pow _ hi)
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
    show x%(10^i*10) = y%(10^i*10) from he]

theorem survives.down (h : survives k e) (hjk : j ≤ k) : survives j e := by
  intro i hi
  rw [← same_digit hi (R_short_congr (Nat.succ_pos j) (Nat.succ_le_succ hjk)
    (Nat.ModEq.refl e))]
  exact h i (by omega)

theorem survives.unique (h : survives j e) (h' : survives j m) :
    e ≡ m [MOD period (j+1)] := by
  have hc := (Nat.modEq_zero_iff_dvd.mpr (R_dvd (j+1) e)).trans
    (Nat.modEq_zero_iff_dvd.mpr (R_dvd (j+1) m)).symm
  have he := (Runs.unique hc h h').eq_of_lt_of_lt (R_lt _ _) (R_lt _ _)
  have hl (t : ℕ) : j+1 ≤ t + period (j+1) := (P_ge _).trans (Nat.le_add_left _ _)
  exact Nat.ModEq.add_right_cancel' _ ((endings j _ _ (hl e) (hl m)).mp he)

theorem survives.modEq (h : survives j e) (he : e ≡ m [MOD period (j+1)]) : survives j m := by
  intro i hi
  rw [← same_digit hi (R_short_congr (Nat.succ_pos _) le_rfl he)]
  exact h i hi

theorem survives.lift (h : survives j e) : ∃ d < 5, survives (j+1) (e + period (j+1)*d) := by
  let z := digit (R (j+2) e) (j+1) % 2
  have hz : z < 2 := Nat.mod_lt _ (by decide)
  have hc : (2-z)%2 = digit (R (j+2) e) (j+1)%2 := by change (2-z)%2=z; omega
  obtain ⟨d,⟨hd,h'⟩,_⟩ := (lifts (Nat.succ_pos j) e (2-z) (by omega)).mpr hc
  refine ⟨d,hd,fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · have hh : e + period (j+1)*d ≡ e [MOD period (j+1)] := by simp [Nat.ModEq]
    rw [same_digit hi (R_short_congr (Nat.succ_pos _) (Nat.le_succ _) hh)]
    exact h i hi
  rw [h']
  omega

theorem parameter_exists (j : ℕ) : ∃ u < 5^j, survives j (1+4*u) := by
  induction j with
  | zero =>
    refine ⟨0,by decide,fun i hi => ?_⟩
    rw [show i = 0 by omega]
    decide
  | succ j ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain ⟨d,hd,he⟩ := h.lift
    refine ⟨u+5^j*d,?_,?_⟩
    · have h' := Nat.mul_le_mul_left (5^j) (show d+1 ≤ 5 from hd)
      rw [Nat.mul_succ] at h'
      rw [pow_succ]
      omega
    rw [show 1+4*(u+5^j*d)=1+4*u+period (j+1)*d by rw [period,Nat.add_sub_cancel]; ring]
    exact he

noncomputable def trunc (j : ℕ) := (parameter_exists j).choose

theorem trunc_spec (j : ℕ) : trunc j < 5^j ∧ survives j (1+4*trunc j) :=
  (parameter_exists j).choose_spec

theorem class_iff (j e : ℕ) : survives j e ↔ e ≡ 1+4*trunc j [MOD period (j+1)] :=
  ⟨fun h => h.unique (trunc_spec j).2,fun h => (trunc_spec j).2.modEq h.symm⟩

theorem unique_class (j : ℕ) : ∃! e, e < period (j+1) ∧ survives j e := by
  have he : 1+4*trunc j < period (j+1) := by
    rw [period,Nat.add_sub_cancel]
    have := (trunc_spec j).1
    omega
  exact ⟨_,⟨he,(trunc_spec j).2⟩,fun e h => ((class_iff _ _).mp h.2).eq_of_lt_of_lt h.1 he⟩

theorem trunc_compat (h : j ≤ k) : trunc k ≡ trunc j [MOD 5^j] :=
  Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
    (Nat.ModEq.add_left_cancel' 1 (((trunc_spec k).2.down h).unique (trunc_spec j).2))

theorem trunc_dvd (j : ℕ) : (5:ℤ)^j ∣ (trunc (j+1) : ℤ) - trunc j := by
  have hc := Int.natCast_modEq_iff.mpr (trunc_compat (Nat.le_succ j)).symm
  simpa using hc.dvd

scoped instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def parameter : ℤ_[5] :=
  PadicInt.ofIntSeq (fun j => (trunc j : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 5 trunc_dvd)

theorem parameter_spec (j : ℕ) :
    PadicInt.toZModPow j parameter = (trunc j : ZMod (5^j)) := by
  simpa [parameter] using
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun j => (trunc j : ℤ)) 5 trunc_dvd j

theorem unique_parameter : ∃! z : ℤ_[5], ∀ j,
    survives j (1+4*(PadicInt.toZModPow j z).val) := by
  refine ⟨parameter,fun j => ?_,fun z hz => ?_⟩
  · rw [parameter_spec,ZMod.val_cast_of_lt (trunc_spec _).1]
    exact (trunc_spec j).2
  apply PadicInt.ext_of_toZModPow.mp
  intro j
  have hh : (PadicInt.toZModPow j z).val ≡ trunc j [MOD 5^j] :=
    Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
      (Nat.ModEq.add_left_cancel' 1 ((hz j).unique (trunc_spec j).2))
  rw [parameter_spec,← hh.eq_of_lt_of_lt (ZMod.val_lt _) (trunc_spec _).1,
    ZMod.natCast_zmod_val]

theorem match_length (hm : 0 < m) (h : oneTwo (2^m)) (hj : 10^j ≤ 2^m) :
    PadicInt.toZModPow j parameter = ((m/4:ℕ) : ZMod (5^j)) := by
  have hjm : j < m := by
    by_contra! hle
    exact (Nat.pow_lt_pow_left (by decide : 2 < 10) hm.ne').not_ge
      (le_trans (Nat.pow_le_pow_right (by decide) hle) hj)
  have he : survives j m := by
    intro i hi
    have hc : R (j+1) m ≡ 2^m [MOD 10^(j+1)] := by
      rw [← R_of_congr (Nat.succ_pos _) hjm (Nat.ModEq.refl m)]
      exact Nat.mod_modEq _ _
    rw [same_digit hi hc]
    exact h i ((Nat.pow_le_pow_right (by decide) (by omega : i ≤ j)).trans hj)
  have hu := (class_iff _ _).mp he
  conv_lhs at hu => rw [Runs.exp_form hm h]
  rw [parameter_spec,ZMod.natCast_eq_natCast_iff]
  exact (Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
    (Nat.ModEq.add_left_cancel' 1 hu)).symm

noncomputable def parameterDigit (i : ℕ) :=
  (PadicInt.toZModPow (i+1) parameter).val / 5^i

theorem zero_run (hm : 0 < m) (h : oneTwo (2^m))
    (hi : Nat.log 5 (m/4) < i) (hi' : i < Nat.log 10 (2^m)) :
    parameterDigit i = 0 := by
  have hp : 10^(i+1) ≤ 2^m := le_trans
    (Nat.pow_le_pow_right (by decide) hi') (Nat.pow_log_le_self _ (by positivity))
  have hl : m/4 < 5^i := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
    (Nat.pow_le_pow_right (by decide) hi)
  have hl' : m/4 < 5^(i+1) := hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [parameterDigit,match_length hm h hp,ZMod.val_cast_of_lt hl',Nat.div_eq_of_lt hl]

theorem half_gap (hu : 2 ≤ u) : u < 5^(u/2) := by
  have h (n : ℕ) (hn : 1 ≤ n) : 2*n+1 < 5^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact lt_of_le_of_lt (by omega) (h (u/2) (by omega))

/-- A concrete long interval of zeros, with length at least u/2. -/
theorem long_run (hu : 2 ≤ u) (h : oneTwo (2^(1+4*u))) (i : ℕ) (hl : u/2 ≤ i)
    (hi : i < u) : parameterDigit i = 0 := by
  have he : (1+4*u)/4 = u := by omega
  apply zero_run (by omega : 0 < 1+4*u) h
  · rw [he]
    exact Nat.log_lt_of_lt_pow (by omega) ((half_gap hu).trans_le
      (Nat.pow_le_pow_right (by decide) hl))
  exact hi.trans_le (Nat.le_log_of_pow_le (by decide) (Runs.size u))

end EvenPowerDigits.Questions
