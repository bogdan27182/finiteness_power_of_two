import EvenPowerDigits.Explicit.Rows
import Mathlib.NumberTheory.Padics.RingHoms

namespace EvenPowerDigits.TwoAdic

noncomputable section

open Finset
open scoped Pointwise Classical

def rep (j : ℕ) (u : ℤ_[2]) : ℤ := (PadicInt.toZModPow j u).val

theorem rep_eq (j : ℕ) (u : ℤ_[2]) :
    PadicInt.toZModPow j u = (rep j u : ZMod (2^j)) := by
  rw [rep,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem reduce_eq (j : ℕ) (u v : ℤ_[2]) :
    PadicInt.toZModPow j u = PadicInt.toZModPow j v ↔ (2:ℤ_[2])^j ∣ u-v := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton,Nat.cast_ofNat]

theorem cast_eq (j : ℕ) (u : ℤ_[2]) (x : ℤ) :
    PadicInt.toZModPow j u = (x : ZMod (2^j)) ↔ (2:ℤ_[2])^j ∣ u-x := by
  rw [← reduce_eq,map_intCast]

theorem cast_dvd (j : ℕ) (x : ℤ) :
    (2:ℤ_[2])^j ∣ (x:ℤ_[2]) ↔ (2:ℤ)^j ∣ x := by
  have h := reduce_eq j (x:ℤ_[2]) 0
  rw [sub_zero,map_zero,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,
    Nat.cast_ofNat] at h
  exact h.symm

theorem five_unit : IsUnit (5:ℤ_[2]) := by
  apply PadicInt.isUnit_iff.mpr
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2)).mpr (by decide : Nat.Coprime 2 5)

theorem exact_div {u a : ℤ_[2]} (h : 2 ∣ u-a) : ∃ z, 10*z = u-a := by
  obtain ⟨z,hz⟩ := h
  refine ⟨(5:ℤ_[2]).inv*z,?_⟩
  rw [hz,show (10:ℤ_[2]) = 2*5 by norm_num,mul_assoc,← mul_assoc (5:ℤ_[2]),
    PadicInt.mul_inv (PadicInt.isUnit_iff.mp five_unit),one_mul]

/-- The selected argument is used only when the parity agrees. -/
def quotient (u a : ℤ_[2]) : ℤ_[2] :=
  if h : 2 ∣ u-a then (exact_div h).choose else 0

theorem quotient_eq {u a : ℤ_[2]} (h : 2 ∣ u-a) : 10*quotient u a = u-a := by
  rw [quotient,dif_pos h]
  exact (exact_div h).choose_spec

variable {u : ℤ_[2]} {j : ℕ} {x : ℤ}

theorem parity (h : PadicInt.toZModPow (j+1) u = (x : ZMod (2^(j+1)))) (a : ℕ) :
    (2:ℤ_[2]) ∣ u-a ↔ (2:ℤ) ∣ x-a := by
  have hd : (2:ℤ_[2]) ∣ u-x :=
    (dvd_pow_self _ (Nat.succ_ne_zero _)).trans ((cast_eq _ _ _).mp h)
  have he := cast_dvd 1 (x-a)
  rw [pow_one,pow_one,Int.cast_sub,Int.cast_natCast] at he
  rw [← he,show u-a = (u-x)+(x-a) by ring,dvd_add_right hd]

theorem quotient_rep (h : PadicInt.toZModPow (j+1) u = (x : ZMod (2^(j+1))))
    (a : ℕ) (ha : (2:ℤ) ∣ x-a) :
    PadicInt.toZModPow j (quotient u a) = (parent j x a : ZMod (2^j)) := by
  have hp := parent_spec j ha
  have hd := (cast_dvd (j+1) _).mpr ((pow_dvd_pow _ (show j+1 ≤ j+2 by omega)).trans hp)
  push_cast at hd
  have hu := (cast_eq _ _ _).mp h
  have he := quotient_eq ((parity h a).mpr ha)
  have hh : (2:ℤ_[2])^(j+1) ∣ 10*(quotient u a - ↑(parent j x a)) := by
    convert dvd_sub hu hd using 1
    rw [mul_sub,he]
    ring
  rw [pow_succ',show (10:ℤ_[2]) = 2*5 by norm_num,mul_assoc,
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2]) ≠ 0),five_unit.dvd_mul_left] at hh
  exact (cast_eq _ _ _).mpr hh

end
end EvenPowerDigits.TwoAdic
