import EvenPowerDigits.Spectrum.Groups

namespace EvenPowerDigits.Spectrum

open Finset
open scoped Classical

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {h : ℕ} {s : Code h} {i : Fin h}

theorem first_term (hs : Starts s i) : ∃ z : ℤ,
    key s = 100^i.val*(freq (s i) + 100*z) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    cases i using Fin.cases with
    | zero => exact ⟨key (Fin.tail s), by simpa using key_head s⟩
    | succ i =>
      obtain ⟨hl,ht⟩ := (starts_succ _ _).mp hs
      obtain ⟨z,hz⟩ := ih ht
      refine ⟨z,?_⟩
      rw [key_head,hl,freq,zero_add,hz,Fin.val_succ,pow_succ',mul_assoc]
      rfl

theorem val_digit {u : ℤ} (hu : ¬ 25 ∣ u) : padicValInt 5 u = if 5 ∣ u then 1 else 0 := by
  have hn : u ≠ 0 := by rintro rfl; simp at hu
  have h₁ := padicValInt_dvd_iff (p := 5) 1 u
  have h₂ := padicValInt_dvd_iff (p := 5) 2 u
  norm_num [hn] at h₁ h₂
  split <;> omega

theorem val_power (i : ℕ) : padicValInt 5 ((100:ℤ)^i) = 2*i := by
  have h₀ : padicValInt 5 100 = 2 := by decide +kernel
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,padicValInt.mul (by positivity) (by decide),ih,h₀]
    omega

theorem group_valuation (hs : Starts s i) :
    padicValInt 5 (key s) = 2*i.val + padicValInt 5 (freq (s i)) ∧
    (padicValInt 5 (key s) = 2*i.val ∨ padicValInt 5 (key s) = 2*i.val+1) := by
  obtain ⟨z,hz⟩ := first_term hs
  have hu := freq_unit _ hs.1
  have hv : ¬ 25 ∣ freq (s i) + 100*z := by omega
  have he : 5 ∣ freq (s i)+100*z ↔ 5 ∣ freq (s i) := by omega
  rw [hz,padicValInt.mul (by positivity) (by omega),val_power,val_digit hu,val_digit hv]
  by_cases hd : 5 ∣ freq (s i) <;> simp [he,hd]

theorem valuation {u : ℤ} (hu : u ∈ group i) :
    u ≠ 0 ∧ (padicValInt 5 u = 2*i.val ∨ padicValInt 5 u = 2*i.val+1) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  have h := (mem_filter.mp hs).2
  exact ⟨(starts_iff s).mp ⟨i,h⟩,(group_valuation h).2⟩

end EvenPowerDigits.Spectrum
