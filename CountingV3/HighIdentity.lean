module

public import CountingV3.HighSplit

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s w k r h : ℕ}

theorem reduce_join (hj : k+h ≤ s+r) (a : R5 s) (u : R5 r) :
    (↑(join a u).val:R5 (k+h)) = (a.val:R5 (k+h)) + 10^s*(u.val:R5 (k+h)) := by
  rw [← Nat.cast_ofNat (R := R5 (k+h)) (n := 10),← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_add,
    Slope.join,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj)

def shifted (s r k h B : ℕ) (p v : ℕ) (m : ℤ) (b : R5 h) :=
  phaseD (s+r) (k+h) (-m*B) (p+10^s*v) +
    pack (0:R5 k) b * (↑(p+10^s*v:ℕ):R5 (k+h))⁻¹

def reflected (s r k h B : ℕ) (p v : ℕ) (m : ℤ) (b : R5 h) :=
  phaseD (s+r) (k+h) (-m*B) (p+10^s*v) -
    pack (0:R5 k) b * (↑(p+10^s*v:ℕ):R5 (k+h))⁻¹

theorem high_identity (he : s+w = k) (hw : w < k) (hj : k+h ≤ s+r)
    {m : ℤ} (hm : m ∈ slice k w) {B : ℕ} (hb : ¬5 ∣ B) (p : ℕ) (a : R5 s) :
    ∃ L : R5 (k+h), IsUnit L ∧ ∀ (v : ℕ) (b : R5 h) (u : R5 r),
      2^(k+h)*shifted s r k h B p v m b =
        2^(k+h)*lowD (s+r) (k+h) B p m +
          10^k*(2^h*mArg p (10^s) L v b.val) ∧
      2^(k+h)*reflected s r k h B p v m b*(↑(join a u).val:R5 (k+h)) =
        2^(k+h)*lowD (s+r) (k+h) B p m*(a.val:R5 (k+h)) +
          10^k*(2^h*gArg a.val p (10^s) L v b.val u.val) := by
  obtain ⟨L,hL,hβ⟩ := unit_factor hm (s+r) (k+h) (by omega) hb
  have h₂ : IsUnit (2:R5 (k+h)) := by simpa using unit_nat (k+h) (by decide : ¬5 ∣ 2)
  refine ⟨2^s*L,(h₂.pow s).mul hL,fun v b u => ?_⟩
  rw [reduce_join hj,shifted,reflected,lowD,phaseD,phaseD,hβ]
  simp only [pack,ZMod.val_zero,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨index_branch he rfl _ _ _ _,last_branch he rfl _ _ _ _ _ _⟩

end
end CountingV3.Projected
