module

public import CountingV3.Cycle

@[expose] public section


/-! Recover the reciprocal frequency using differences between two upper
words. A common phase drops out of each inner sum. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits EvenPowerDigits.Lift
open scoped Classical

variable {s J W V U : ℕ}

theorem int_cast {x y : ℤ} :
    (x : ZMod (5^s)) = y ↔ x ≡ y [ZMOD 5^s] := by
  rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow,Nat.cast_ofNat]

theorem unit_cast (hs : 0 < s) {d : ℤ} (hd : ¬5 ∣ d) : IsUnit (d : ZMod (5^s)) := by
  obtain ⟨z,_,he⟩ := inverse hd s hs
  have hh := (int_cast (s := s)).mpr he
  rw [Int.cast_mul,Int.cast_one,mul_comm] at hh
  exact IsUnit.of_mul_eq_one _ hh

def xi (C : Units5 s) (h W : ℕ) : ℕ :=
  (C.val * h * (W : ZMod (5^s))⁻¹).val

theorem coefficient_perm (hs : 0 < s) {H : ℤ} (hh : ¬5 ∣ H) :
    ∃ perm : Units5 s ≃ Units5 s, ∀ (u : Units5 s) (D : ℤ),
      (D : ZMod (5^s)) * u.val = 1 → ∀ h W : ℕ, ¬ 5 ∣ W →
      (xi (perm u) h W:ℤ) * W * H ≡ 2^(2*s) * (4*D*h) [ZMOD 5^s] := by
  let d := (2:ℤ)^(2*s) * 4
  have hd : ¬ 5 ∣ d := unit_mul (unit_two _) (by decide)
  let c := (unit_cast hs hd).unit * (unit_cast hs hh).unit⁻¹
  refine ⟨(Equiv.inv _).trans (Equiv.mulLeft c),?_⟩
  intro u D hD h W hW
  have hw := (ZMod.isUnit_iff_coprime W (5^s)).mpr
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr hW).symm.pow_right _)
  have he : (u⁻¹).val = (D : ZMod (5^s)) := by
    apply u.isUnit.mul_right_cancel
    rw [hD,Units.inv_mul]
  have hc : c.val * (H : ZMod (5^s)) = d := by
    change ((d : ZMod (5^s)) * ((unit_cast hs hh).unit⁻¹).val) * (unit_cast hs hh).unit.val = _
    rw [mul_assoc,Units.inv_mul,mul_one]
  rw [← int_cast]
  change (↑((xi (c * u⁻¹) h W:ℤ) * W * H) : ZMod (5^s)) = _
  simp only [xi,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
    ZMod.natCast_zmod_val,Units.val_mul,he]
  calc
    _ = (c.val * (H:ZMod (5^s))) * D * h * ((W:ZMod (5^s)) * (W:ZMod (5^s))⁻¹) := by ring
    _ = _ := by rw [hc,ZMod.mul_inv_of_unit _ hw]; unfold d; push_cast; ring

theorem index_low (hs : 0 < s) (hr : (⟨W,V⟩ : Pair) ∈ pairs s J) :
    (2:ℤ)^idx s J ⟨W,V⟩ ≡ W [ZMOD 10^s] := by
  have h := (idx_spec hs hr).2.of_dvd (pow_dvd_pow (10:ℤ) (by omega : s ≤ 2*s))
  refine h.trans ?_
  simp only [packed,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (Int.add_mul_emod_self_left _ _ _)

theorem index_diff (hs : 0 < s) (hv : (⟨W,V⟩ : Pair) ∈ pairs s J)
    (hu : (⟨W,U⟩ : Pair) ∈ pairs s J)
    (hl : idx s J ⟨W,U⟩ ≤ idx s J ⟨W,V⟩) :
    ∃ k : ℕ, idx s J ⟨W,V⟩ = idx s J ⟨W,U⟩ + period s * k := by
  have hh := (index_low hs hv).trans (index_low hs hu).symm
  have h₁ := (idx_spec hs hv).1
  have h₂ := (idx_spec hs hu).1
  have hn := periodic hs (by omega : s ≤ idx s J ⟨W,V⟩)
    (by omega : s ≤ idx s J ⟨W,U⟩) (by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact hh)
  have hd : period s ∣ idx s J ⟨W,V⟩ - idx s J ⟨W,U⟩ := by
    have := hn.symm.dvd
    rw [← Int.natCast_sub hl] at this
    exact_mod_cast this
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by omega⟩

theorem upper_diff (hs : 0 < s) (hv : (⟨W,V⟩ : Pair) ∈ pairs s J)
    (hu : (⟨W,U⟩ : Pair) ∈ pairs s J)
    {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {k : ℕ} (hk : idx s J ⟨W,V⟩ = idx s J ⟨W,U⟩ + period s * k) :
    (V:ℤ)-U ≡ 2^(idx s J ⟨W,U⟩-s)*H*k [ZMOD 10^s] := by
  obtain ⟨hi,h₁⟩ := idx_spec hs hu
  have h₂ := (idx_spec hs hv).2
  rw [hk,two_mul] at h₂
  rw [two_mul] at hi h₁
  have hz := h₂.symm.trans ((shift_congr le_rfl hi hH k).trans (h₁.add_right _))
  simp only [packed,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] at hz
  rw [add_assoc (W:ℤ),← mul_add] at hz
  have hh := Int.ModEq.mul_left_cancel' (by positivity : (10:ℤ)^s ≠ 0)
    ((Int.ModEq.refl _).add_left_cancel hz)
  rw [add_assoc] at hh
  have h := ((Int.ModEq.refl _).add_left_cancel hh).sub_right (U:ℤ)
  rwa [add_sub_cancel_left] at h

theorem link (hs : 0 < s) (hv : (⟨W,V⟩ : Pair) ∈ pairs s J)
    (hu : (⟨W,U⟩ : Pair) ∈ pairs s J)
    {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {k : ℕ} (hk : idx s J ⟨W,V⟩ = idx s J ⟨W,U⟩ + period s * k)
    {z B : ℤ} (hz : z*W*H ≡ 2^(2*s)*B [ZMOD 5^s]) :
    z*((V:ℤ)-U) ≡ 2^s*(B*k) [ZMOD 10^s] := by
  let i := idx s J ⟨W,U⟩
  have hi : 2*s ≤ i := (idx_spec hs hu).1
  have hw := (index_low hs hu).of_dvd (pow_dvd_pow_of_dvd (by decide : (5:ℤ) ∣ 10) s)
  have he : z * (2:ℤ)^i * H ≡ 2^(2*s)*B [ZMOD 5^s] :=
    ((hw.mul_left z).mul_right H).trans hz
  rw [show (2:ℤ)^i = 2^(2*s)*2^(i-2*s) by rw [← pow_add,Nat.add_sub_of_le hi],← mul_assoc,
    mul_comm z, mul_assoc (2^(2*s):ℤ), mul_assoc (2^(2*s):ℤ)] at he
  have hc : z*2^(i-2*s)*H ≡ B [ZMOD 5^s] := by
    rw [← int_cast] at he ⊢
    rw [Int.cast_mul,Int.cast_mul _ B] at he
    exact (unit_cast hs (unit_two (2*s))).mul_left_cancel he
  have hf := (hc.mul_right (k:ℤ)).mul_left' (c := (2:ℤ)^s)
  rw [← mul_pow,show (2:ℤ)*5=10 by decide] at hf
  refine ((upper_diff hs hv hu hH hk).mul_left z).trans ?_
  change z * (2^(i-s)*H*k) ≡ _ [ZMOD 10^s]
  rw [show i-s = s+(i-2*s) by omega,pow_add]
  convert hf using 1
  ring

end
end CountingV3
