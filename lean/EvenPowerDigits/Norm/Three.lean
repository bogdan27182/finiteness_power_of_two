import EvenPowerDigits.Norm.Cosets

namespace EvenPowerDigits.Norms

open Finset

variable {x y k r n : ℕ} {V A B : ℤ}

theorem word_unique (hx : x ∈ words k) (hy : y ∈ words k) (hc : x ≡ y [MOD 5^k]) :
    x = y := by
  induction k generalizing x y with
  | zero => simp [words] at hx hy; omega
  | succ k ih =>
    obtain ⟨hl,hx⟩ := (mem_words_succ _ _).mp hx
    obtain ⟨hr,hy⟩ := (mem_words_succ _ _).mp hy
    have hc' := hc.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))
    have hd : x%10 = y%10 := by
      change x%5 = y%5 at hc'
      omega
    have h : 10*(x/10) ≡ 10*(y/10) [MOD 5^(k+1)] := by
      apply Nat.ModEq.add_left_cancel' (x%10)
      rw [Nat.mod_add_div,hd,Nat.mod_add_div]
      exact hc
    rw [pow_succ',show 10 = 5*2 by decide,mul_assoc,mul_assoc] at h
    have he := ih hx hy (Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime (5^k) 2 from (by decide : Nat.Coprime 5 2).pow_left _)
      (Nat.ModEq.mul_left_cancel' (by decide : (5:ℕ) ≠ 0) h))
    omega

theorem freq_inj (hA : ¬5 ∣ A)
    (hc : linFreq r n k A B x ≡ linFreq r n k A B y [ZMOD 5^(n+k)]) :
    x ≡ y [MOD 5^k] := by
  have hd := Int.modEq_iff_dvd.mp hc
  let D : ℤ := 2^(n+k) * (2^r * (2*A))
  have hu : ¬ 5 ∣ D :=
    Lift.unit_mul (Lift.unit_two _) (Lift.unit_mul (Lift.unit_two _) (Lift.unit_mul (by decide) hA))
  rw [show linFreq r n k A B y - linFreq r n k A B x =
    5^n * (D*((y:ℤ)-x)) by unfold linFreq D; ring, pow_add,
    mul_dvd_mul_iff_left (by positivity)] at hd
  apply Nat.modEq_of_dvd
  push_cast
  exact (Lift.prime5.coprime_iff_not_dvd.mpr hu).pow_left.dvd_of_dvd_mul_left hd

theorem word_limit (hk : k ≤ r) (hr : r ≤ k+1) (hx : x ∈ words r) :
    x / (2^r*5^k) < 3 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have he : 2^k*5^k = (10:ℕ)^k := by rw [← mul_pow]; rfl
  rcases Nat.eq_or_lt_of_le hk with h|h
  · rw [← h,he]
    rw [← h] at hx
    have := mem_range.mp (mem_filter.mp hx).1
    omega
  rw [show r = k+1 by omega] at hx ⊢
  have ht := ((mem_words_split k 1 x).mp hx).2
  have hz : x/10^k < 5 := by
    have hh := (mem_filter.mp ht).2 0 (by simp)
    have hl := mem_range.mp (mem_filter.mp ht).1
    unfold digit at hh
    simp at hl hh
    omega
  have hb := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^k)).mp hz
  rw [pow_succ',mul_assoc,he]
  omega

/-- At odd q the fixed parity removes two of the five choices for the
last low digit. Combining the 2-adic and 5-adic congruences records
this directly as a modulus of size twice 10^k. -/
theorem at_most_three (hk : k ≤ r) (hr : r ≤ k+1)
    (n : ℕ) (V A B : ℤ) (hA : ¬5 ∣ A) :
    Repetitions 3 (n+k) (fiber r V) (linFreq r n k A B) := by
  intro c
  rw [← card_range 3]
  apply card_le_card_of_injOn (fun x => x/(2^r*5^k))
  · intro x hx
    exact mem_range.mpr (word_limit hk hr (mem_filter.mp (mem_filter.mp hx).1).1)
  intro x hx y hy he
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy
  have h₅ := freq_inj hA (hcx.trans hcy.symm)
  have hc : (x:ℤ) ≡ y [ZMOD 2^r] :=
    (Int.modEq_iff_dvd.mpr (mem_filter.mp hx).2).symm.trans
      (Int.modEq_iff_dvd.mpr (mem_filter.mp hy).2)
  have h₂ : x ≡ y [MOD 2^r] := by exact_mod_cast hc
  have eq := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 5).pow r k)).mp ⟨h₂,h₅⟩
  dsimp only at he
  rw [← Nat.mod_add_div x (2^r*5^k),← Nat.mod_add_div y (2^r*5^k),he,show x % (2^r*5^k) = y % (2^r*5^k) from eq]

end EvenPowerDigits.Norms
