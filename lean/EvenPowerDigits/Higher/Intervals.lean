import EvenPowerDigits.Higher.Segments
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Exact interval endpoints for the two versions of Corollary 4.5. -/

namespace EvenPowerDigits.Higher

open Finset Lift
open scoped Classical

variable {s w L R a : ℕ} {τ : ℤ}

noncomputable def classOn (s w L R : ℕ) (τ : ℤ) (a : ℕ) :=
  (Ico L R).filter fun n => n % period s = a ∧ Low (s+w) n τ

theorem interval_segment (hl : L + period s * 5^w ≤ R)
    (hu : R ≤ L + 7 * (period s * 5^w)) (hne : (classOn s w L R τ a).Nonempty) :
    ∃ m T : ℕ, L ≤ m ∧ m < L+period s ∧ m % period s = a ∧
      5^w ≤ T ∧ T ≤ 7*5^w ∧ classOn s w L R τ a = segment s w m T τ := by
  obtain ⟨n,hn⟩ := hne
  obtain ⟨hn,ha,_⟩ := mem_filter.mp hn
  obtain ⟨hnl,_⟩ := mem_Ico.mp hn
  let m := L + (n-L) % period s
  have hp := period_pos s
  have hm : L ≤ m := Nat.le_add_right _ _
  have hm' : m < L+period s := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  have hma : m % period s = a := by
    unfold m
    rw [Nat.add_mod_mod,Nat.add_sub_of_le hnl,ha]
  have hmR : m < R := by have := Nat.le_mul_of_pos_right (period s) (show 0 < 5^w by positivity); omega
  let T := (R-1-m)/period s + 1
  have ht (t : ℕ) : t < T ↔ m + period s*t < R := by
    rw [show t < T ↔ t ≤ (R-1-m)/period s from Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp,
      Nat.mul_comm t]
    omega
  have h₁ : 5^w ≤ T := by
    have h₀ : m + period s*(5^w-1) < R := by
      have hh := Nat.mul_succ (period s) (5^w-1)
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (5:ℕ)))] at hh
      omega
    have := (ht _).mpr h₀
    omega
  have h₂ : T ≤ 7 * 5^w := by
    by_contra! h
    have := (ht _).mp h
    rw [Nat.mul_left_comm (period s) 7] at this
    omega
  refine ⟨m,T,hm,hm',hma,h₁,h₂,?_⟩
  ext k
  rw [classOn,mem_filter,mem_Ico,mem_segment]
  constructor
  · rintro ⟨⟨hkl,hkr⟩,hka,hk⟩
    have hc : m ≡ k [MOD period s] := hma.trans hka.symm
    have hmk := hc.le_of_lt_add (by omega)
    obtain ⟨t,ht'⟩ := (Nat.modEq_iff_dvd' hmk).mp hc
    exact ⟨⟨t,(ht _).mpr (by omega),by omega⟩,hk⟩
  rintro ⟨⟨t,ht',rfl⟩,hk⟩
  exact ⟨⟨by omega,(ht _).mp ht'⟩,by rw [Nat.add_mul_mod_self_left,hma],hk⟩

theorem period_mul (hs : 0 < s) (w : ℕ) : period s * 5^w = 4*5^(s+w-1) := by
  rw [period,mul_assoc,← pow_add,show s-1+w=s+w-1 by omega]

/-- The window of the main statement has exactly one period. -/
noncomputable def suffixClass (s w : ℕ) (τ : ℤ) (a : ℕ) :=
  classOn s w (5^(s+w-1)) (5^(s+w)) τ a

theorem suffix_segment (hw : 1 ≤ w) (hws : w ≤ s) (hne : (suffixClass s w τ a).Nonempty) :
    ∃ m : ℕ, 2*s+w ≤ m ∧ 5^(s+w-1) ≤ m ∧ m < 5^(s+w-1)+period s ∧
      m % period s = a ∧ suffixClass s w τ a = segment s w m (5^w) τ := by
  let l := s+w-1
  have hj : s+w = l+1 := by unfold l; omega
  obtain ⟨n,hn⟩ := hne
  obtain ⟨hn,ha,_⟩ := mem_filter.mp hn
  have hn' : n ∈ window l := by rw [window,← hj]; exact hn
  obtain ⟨m,hm,hm',hma,h⟩ := param_window (by omega) hj hn' ha
  have := window_large (by unfold l; omega : 1 ≤ l)
  refine ⟨m,by omega,hm,hm',hma,?_⟩
  ext k
  rw [suffixClass,classOn,mem_filter,mem_segment,← and_assoc]
  refine and_congr_left fun _ => ?_
  have he := h k
  rw [window,← hj] at he
  exact he.trans (by simp only [eq_comm])

/-- The precise size in Lemma 4.1. -/
theorem suffix_card (hw : 1 ≤ w) (hws : w ≤ s) (hne : (suffixClass s w τ a).Nonempty) :
    ∃ v : ℕ, v < 2^w ∧ ((suffixClass s w τ a).card:ℤ) = f w v := by
  obtain ⟨m,hm,_,_,_,he⟩ := suffix_segment hw hws hne
  rw [he] at hne ⊢
  have hl := low_of_nonempty hw hws (by omega : s+w ≤ m) hne
  obtain ⟨A⟩ := affine_exists hw hws (by omega : s+w ≤ m) hl
  exact ⟨A.v,A.hv,A.card hw⟩

noncomputable def dyadicClass (X : ℝ) (s w : ℕ) (τ : ℤ) (a : ℕ) :=
  classOn s w ⌈X⌉₊ ⌈2*X⌉₊ τ a

theorem mem_dyadic {X : ℝ} {n : ℕ} :
    n ∈ dyadicClass X s w τ a ↔ (X ≤ n ∧ (n:ℝ) < 2*X) ∧ n % period s = a ∧ Low (s+w) n τ := by
  rw [dyadicClass,classOn,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem dyadic_segment {X : ℝ} (hx : 1 ≤ X) (hw : 1 ≤ w) (hws : w ≤ s)
    (hj : s+w = ⌊Real.logb 5 X⌋₊) (hne : (dyadicClass X s w τ a).Nonempty) :
    ∃ m T : ℕ, 2*s+w ≤ m ∧ 5^w ≤ T ∧ T ≤ 7*5^w ∧
      dyadicClass X s w τ a = segment s w m T τ := by
  have hp : 0 < X := by linarith
  have h₀ : (5:ℝ)^(s+w) ≤ X := by
    rw [hj,← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hp).mp
      (Nat.floor_le (Real.logb_nonneg (by norm_num) hx))
  have h₁ : X < (5:ℝ)^(s+w+1) := by
    rw [hj,← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) hp).mp (Nat.lt_floor_add_one _)
  have he : 5^(s+w) = 5^(s+w-1)*5 := by
    rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hl : ⌈X⌉₊ + period s * 5^w ≤ ⌈2*X⌉₊ := by
    have h : ⌈X⌉₊ + 5^(s+w) ≤ ⌈2*X⌉₊ := by
      rw [← Nat.ceil_add_natCast hp.le]
      apply Nat.ceil_mono
      push_cast
      linarith
    rw [period_mul (by omega : 0 < s)]
    omega
  have hu : ⌈2*X⌉₊ ≤ ⌈X⌉₊ + 7*(period s*5^w) := by
    have h : ⌈2*X⌉₊ ≤ ⌈X⌉₊ + 5^(s+w+1) := by
      rw [← Nat.ceil_add_natCast hp.le]
      apply Nat.ceil_mono
      push_cast
      linarith
    rw [period_mul (by omega : 0 < s)]
    rw [pow_succ] at h
    omega
  obtain ⟨m,T,hm,_,_,ht,hT,h⟩ := interval_segment hl hu hne
  have h₂ : 5^(s+w) ≤ ⌈X⌉₊ := by exact_mod_cast h₀.trans (Nat.le_ceil X)
  have := window_large (by omega : 1 ≤ s+w)
  exact ⟨m,T,by omega,ht,hT,h⟩

end EvenPowerDigits.Higher
