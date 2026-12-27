module

public import CountingV3.ValuationSlices

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i k w B p : ℕ}

def residues (k w : ℕ) := univ.filter (fun d : R5 k => 5^w ∣ d.val ∧ ¬5^(w+1) ∣ d.val)
def lowD (i k B p : ℕ) (m : ℤ) := phaseD i k (-m*B) p

theorem unitD (i k : ℕ) (hb : ¬5 ∣ B) (hp : ¬5 ∣ p) :
    ∃ z : R5 k, IsUnit z ∧ ∀ m : ℤ, lowD i k B p m = z*(m:R5 k) := by
  refine ⟨-((2:R5 k)^i*B*p),?_,fun m => ?_⟩
  · have hh : IsUnit (2:R5 k) := by simpa using unit_nat k (by decide : ¬5 ∣ 2)
    exact (((hh.pow i).mul (unit_nat k hb)).mul (unit_nat k hp)).neg
  unfold lowD phaseD
  push_cast
  ring

theorem low_dvd (i : ℕ) (hb : ¬5 ∣ B) (hp : ¬5 ∣ p) (m : ℤ) (hw : w ≤ k) :
    5^w ∣ (lowD i k B p m).val ↔ (5:ℤ)^w ∣ m := by
  let f := ZMod.castHom (pow_dvd_pow 5 hw) (R5 w)
  obtain ⟨z,hz,he⟩ := unitD i k hb hp
  have hh (a : R5 k) : (a.val:R5 w) = f a := by
    rw [← map_natCast f,ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_eq_zero_iff,hh,he,map_mul,(hz.map f).mul_right_eq_zero,map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]

theorem low_sum (i : ℕ) (hb : ¬5 ∣ B) (hp : ¬5 ∣ p) (hw : w < k)
    (g : R5 k → ℝ) (hg : ∀ d, 0 ≤ g d) :
    ∑ m ∈ slice k w, g (lowD i k B p m) ≤ 2*∑ d ∈ residues k w, g d := by
  let f (m : ℤ) := (decide (m<0),lowD i k B p m)
  have he : Set.InjOn f (↑(slice k w)) := by
    intro m hm n hn h
    obtain ⟨z,hz,hu⟩ := unitD i k hb hp
    have e := congrArg Prod.snd h
    change lowD i k B p m = lowD i k B p n at e
    rw [hu,hu] at e
    have hd := ((ZMod.intCast_eq_intCast_iff ..).mp (hz.mul_left_cancel e)).dvd
    have hl := mem_Ioo.mp (mem_erase.mp (mem_filter.mp hm).1).2
    have hr := mem_Ioo.mp (mem_erase.mp (mem_filter.mp hn).1).2
    have hh : m < 0 ↔ n < 0 := by simpa [f] using congrArg Prod.fst h
    have hd' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      push_cast at hd ⊢
      have hh' : (5:ℤ)^k = ↑(5^k:ℕ) := by norm_cast
      omega)
    omega
  have hs : (slice k w).image f ⊆ (univ : Finset Bool) ×ˢ residues k w := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    have hh := (mem_filter.mp hm).2
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      (low_dvd i hb hp m hw.le).mpr hh.1,mt (low_dvd i hb hp m hw).mp hh.2⟩⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun u => g u.2) hs (fun _ _ _ => hg _)
  rw [sum_image he,sum_product] at ht
  simpa [f,two_mul] using ht

end
end CountingV3.Projected
