module

public import EvenPowerDigits.WordSplit

@[expose] public section


/-! Linearization of the word sum and multiplicity of its frequencies. -/

namespace EvenPowerDigits

open Finset

noncomputable def linear (j : ℕ) (V a : ℤ) (t : ℝ) : ℝ :=
  ‖∑ x ∈ fiber j V, e ((x:ℝ)*(a+t) / 10^j)‖

theorem linear_nonneg (j : ℕ) (V a : ℤ) (t : ℝ) : 0 ≤ linear j V a t := norm_nonneg _

/-- Bounded multiplicity permits different word residues V for different
frequencies. Ten is sufficient even with one extra low digit. -/
def Multiplicity (j : ℕ) (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ c : ℤ, (S.filter (fun x => a x ≡ c [ZMOD 5^j])).card ≤ 10

abbrev CosetWith (Λ ρ D : ℝ) : Prop :=
  ∀ n k : ℕ, ∀ S : Finset ℕ, ∀ a U : ℕ → ℤ, ∀ b : ℤ,
    Multiplicity (n+k) S a → (∀ x ∈ S, a x ≡ b [ZMOD 5^n]) →
    (∑ x ∈ S, linear (n+k) (U x) (a x) 0 ^ 4) ≤
      D * ((5/2)^(n+k) * Λ^n)^4 * ρ^k

def CosetAt (Λ ρ : ℝ) : Prop := ∃ D : ℝ, 0 < D ∧ CosetWith Λ ρ D

abbrev CosetFourth := CosetAt (6/5)

private theorem word_inj {r k x y : ℕ} (hk : k ≤ r)
    (hx : x ∈ words r) (hy : y ∈ words r)
    (hc : x ≡ y [MOD 5^k]) (he : x/10^k = y/10^k) : x = y := by
  induction k generalizing r x y with
  | zero => simpa using he
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r =>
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
      have h' : x/10 ≡ y/10 [MOD 5^k] := by
        rw [pow_succ',show 10 = 5*2 by decide,mul_assoc,mul_assoc] at h
        exact Nat.ModEq.cancel_left_of_coprime
          (show Nat.Coprime (5^k) 2 from (by decide : Nat.Coprime 5 2).pow_left _)
          (Nat.ModEq.mul_left_cancel' (by decide : (5:ℕ) ≠ 0) h)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
      have := ih (by omega : k ≤ r) hx hy h' he
      omega

def linFreq (r n k : ℕ) (A B : ℤ) (x : ℕ) : ℤ :=
  2^(n+k) * (2^r * (5^n * 2 * A * x + B))

theorem linFreq_coset (r n k : ℕ) (A B : ℤ) (x : ℕ) :
    linFreq r n k A B x ≡ 2^(n+k) * (2^r * B) [ZMOD 5^n] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(2^(n+k) * (2^r * 2 * A * x)),?_⟩
  unfold linFreq
  ring

theorem linFreq_mult {r k : ℕ} (hk : k ≤ r) (hr : r ≤ k+1)
    (n : ℕ) (V A B : ℤ) (hA : ¬5 ∣ A) :
    Multiplicity (n+k) (fiber r V) (linFreq r n k A B) := by
  intro c
  rw [← card_range 10]
  apply card_le_card_of_injOn (fun x => x/10^k)
  · intro x hx
    have hh := (mem_filter.mp (mem_filter.mp hx).1).1
    have hlt : x < 10^r := mem_range.mp (mem_filter.mp hh).1
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
    exact hlt.trans_le (pow_le_pow_right₀ (by decide) hr)
  · intro x hx y hy he
    obtain ⟨hx,hcx⟩ := mem_filter.mp hx
    obtain ⟨hy,hcy⟩ := mem_filter.mp hy
    refine word_inj hk (mem_filter.mp hx).1 (mem_filter.mp hy).1 ?_ he
    have hd := Int.modEq_iff_dvd.mp (hcx.trans hcy.symm)
    let D : ℤ := 2^(n+k) * (2^r * (2*A))
    have hu : ¬ 5 ∣ D :=
      Lift.unit_mul (Lift.unit_two _) (Lift.unit_mul (Lift.unit_two _) (Lift.unit_mul (by decide) hA))
    rw [show linFreq r n k A B y - linFreq r n k A B x =
      5^n * (D*((y:ℤ)-x)) by unfold linFreq D; ring, pow_add,
      mul_dvd_mul_iff_left (by positivity)] at hd
    apply Nat.modEq_of_dvd
    push_cast
    exact (Lift.prime5.coprime_iff_not_dvd.mpr hu).pow_left.dvd_of_dvd_mul_left hd

theorem quadratic_step {r n k : ℕ} (hk : k ≤ r) (A B : ℤ) (x z : ℕ) :
    chi (r+k) (A*((x+10^r*z:ℕ):ℤ)^2) * chi (r+(n+k)) (B*(x+10^r*z:ℕ)) =
    (chi (r+k) (A*(x:ℤ)^2) * chi (r+(n+k)) (B*x)) *
      e ((z:ℝ) * ((linFreq r n k A B x : ℝ)+0) / 10^(n+k)) := by
  let L : ℤ := 2^r * (5^n * 2 * A * x + B)
  have he : e ((z:ℝ) * ((linFreq r n k A B x : ℝ)+0) / 10^(n+k)) =
      chi (n+k) (L*z) := by
    change e ((z:ℝ) * (((2^(n+k) * L : ℤ):ℝ)+0) / 10^(n+k)) = _
    unfold chi
    push_cast
    rw [show (10:ℝ) = 2*5 by norm_num,mul_pow, add_zero]
    field_simp
  have hc (X : ℕ) : chi (r+k) (A*(X:ℤ)^2) * chi (r+(n+k)) (B*X) =
      chi (r+(n+k)) (5^n * (A*(X:ℤ)^2) + B*X) := by
    rw [chi_add,show r+(n+k) = n+(r+k) by omega, chi_shift]
  rw [hc, hc, he, ← chi_shift r (n+k) (L*z), ← chi_add]
  apply chi_congr
  symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨u,hu⟩ := pow_dvd_pow (5:ℤ) (show r+(n+k) ≤ n+r*2 by omega)
  rw [pow_add (5:ℤ) n (r*2), pow_mul] at hu
  refine ⟨u * (A*(2^r)^2*z^2),?_⟩
  unfold L
  push_cast
  rw [show (10:ℤ) = 2*5 by decide, mul_pow]
  linear_combination A*(2^r)^2*(z:ℤ)^2 * hu

theorem quadratic_le_linear {r k : ℕ} (hk : k ≤ r) (n : ℕ) (V A B : ℤ) :
    ∃ U : ℕ → ℤ, ‖quadratic (r+(n+k)) (r+k) V A B‖ ≤
      ∑ x ∈ fiber r V, linear (n+k) (U x) (linFreq r n k A B x) 0 := by
  obtain ⟨U,hU⟩ := fiber_split r (n+k) V
  refine ⟨U,?_⟩
  rw [quadratic, hU]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun x _ => ?_))
  simp_rw [quadratic_step hk, ← mul_sum]
  rw [norm_mul, norm_mul, norm_chi, norm_chi, one_mul, one_mul]
  exact le_rfl

end EvenPowerDigits
