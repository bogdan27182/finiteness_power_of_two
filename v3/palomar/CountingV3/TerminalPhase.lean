module

public import CountingV3.Expansion

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s r k w : ℕ}

def shiftArg (s : ℕ) (a : R5 s) (p v : ℕ) (u : R5 r) :=
  (a.val:R5 r)*v + u*↑(p+10^s*v)

theorem shift_perm (hs : 0 < s) (a : R5 s) {p : ℕ} (hp : ¬5 ∣ p) (v : ℕ) :
    ∃ e : Equiv.Perm (R5 r), ∀ u, e u = shiftArg s a p v u := by
  have hh : ¬5 ∣ p+10^s*v := by
    rwa [← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ((by decide : 5 ∣ 10).trans
      (dvd_pow_self _ hs.ne')) _)]
  exact ⟨(Units.mulRight (unit_nat r hh).unit).trans (Equiv.addLeft ((a.val:R5 r)*v)),fun _ => rfl⟩

theorem shift_split (x : ℝ) (a : R5 s) (p v : ℕ) (u : R5 r) :
    phi (s+r) x (join a u * ↑(p+10^s*v)) =
      ∑ n ∈ range (2^s), weight s r n (x+↑(a.val*p)) *
        phi r (branch s r n (x+↑(a.val*p))) (shiftArg s a p v u) := by
  let z := a.val*v+u.val*(p+10^s*v)
  have he : join a u * (↑(p+10^s*v:ℕ):R5 (s+r)) = ↑(a.val*p+10^s*z) := by
    unfold Slope.join z
    push_cast
    ring
  have hz : shiftArg s a p v u = (z:R5 r) := by simp [z,shiftArg]
  rw [he,phi_cast,Nat.cast_add,Nat.cast_mul (10^s),Nat.cast_pow,Nat.cast_ofNat,
    ← add_assoc,lift_split,hz]
  simp_rw [phi_cast]

theorem vanish (hs : s+w = k) {m : ℤ} (hm : (5:ℤ)^w ∣ m) :
    (10:R5 k)^s * (m:R5 k) = 0 := by
  rw [← Int.cast_ofNat (n := 10),← Int.cast_pow,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_pow,Nat.cast_ofNat,← hs,pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : (5:ℤ) ∣ 10) _) hm

theorem low_constant (hs : s+w = k) {m : ℤ} (hm : m ∈ slice k w)
    (i B p v : ℕ) : lowD i k B (p+10^s*v) m = lowD i k B p m := by
  unfold lowD phaseD
  push_cast
  linear_combination -(2:R5 k)^i*B*v*(vanish hs (mem_filter.mp hm).2.1)

theorem arg_constant (hs : s+w = k) {m : ℤ} (hm : m ∈ slice k w)
    (i B p : ℕ) (a : R5 s) (u : R5 r) (hk : k ≤ s+r) :
    (↑(join a u).val:R5 k)*lowD i k B p m =
      (a.val:R5 k)*lowD i k B p m := by
  have h₀ := (mem_filter.mp hm).2.1
  have hh : (↑(join a u).val:R5 k) = ↑(a.val+10^s*u.val:ℕ) := by
      rw [Slope.join,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)
  rw [hh]
  unfold lowD phaseD
  push_cast
  linear_combination -(2:R5 k)^i*B*p*u.val*(vanish hs h₀)

end
end CountingV3.Projected
