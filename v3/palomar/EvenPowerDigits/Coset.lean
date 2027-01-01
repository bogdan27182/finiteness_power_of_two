module

public import EvenPowerDigits.FourthStep
public import EvenPowerDigits.Quadratic

@[expose] public section


/-! The unrestricted fourth moment implies the coset estimate by peeling
one common digit at a time. -/

namespace EvenPowerDigits

open Finset

abbrev FourthWith (ρ D : ℝ) : Prop :=
  ∀ j : ℕ, ∀ S : Finset ℕ, ∀ a U : ℕ → ℤ, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Multiplicity j S a →
    ∑ x ∈ S, linear j (U x) (a x) t ^ 4 ≤ D * ((5/2)^j)^4 * ρ^j

def FourthMoment (ρ : ℝ) : Prop := ∃ D : ℝ, 0 < D ∧ FourthWith ρ D

theorem translate_mem {z : ℤ} {t : ℝ} (hz : 0 ≤ z) (hu : z < 10)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : translate z t ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ : (0:ℝ) ≤ z := by exact_mod_cast hz
  have h₁ : (z:ℝ) ≤ 9 := by exact_mod_cast (show z ≤ 9 by omega)
  unfold translate
  constructor <;> linarith [ht.1,ht.2]

theorem coset_with {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) (h : FourthWith ρ D) :
    CosetWith (6/5) ρ D := by
  have he (n k : ℕ) (S : Finset ℕ) (a U : ℕ → ℤ) (b : ℤ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (hm : Multiplicity (n+k) S a) (ha : ∀ x ∈ S, a x ≡ b [ZMOD 5^n]) :
      ∑ x ∈ S, linear (n+k) (U x) (a x) t ^ 4 ≤
        D * ((5/2)^(n+k) * (6/5)^n)^4 * ρ^k := by
    induction n generalizing a b t with
    | zero => simpa using h k S a U t ht (by simpa using hm)
    | succ n ih =>
      rw [Nat.succ_add] at hm ⊢
      let z := b%5
      have hz : b ≡ z [ZMOD 5] := (Int.mod_modEq _ _).symm
      have hz' : b ≡ z+5 [ZMOD 5] := by simp [z,Int.ModEq]
      have haux {u : ℤ} (hu : b ≡ u [ZMOD 5]) :
          ∀ x ∈ S, a x ≡ u [ZMOD 5] :=
        fun x hx => ((ha x hx).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero n))).trans hu
      obtain ⟨L,hL⟩ := children (haux hz) (n+k)
      obtain ⟨R,hR⟩ := children (haux hz') (n+k)
      obtain ⟨l,hl⟩ := child_exists hz n
      obtain ⟨r,hr⟩ := child_exists hz' n
      let M := D * ((5/2)^(n+k) * (6/5)^n)^4 * ρ^k
      have h₀ := ih L l _ (translate_mem (z := z) (by unfold z; omega) (by unfold z; omega) ht)
        (hL.multiplicity hm) (hL.residue (by omega) ha hl)
      have h₁ := ih R r _ (translate_mem (z := z+5) (by unfold z; omega) (by unfold z; omega) ht)
        (hR.multiplicity hm) (hR.residue (by omega) ha hr)
      have hh := fourth_step U t hL hR (M := M) (A := 1) (B := 1) zero_lt_one zero_lt_one
        (by simpa using h₀) (by simpa using h₁)
      rw [mul_one,mul_one, show translate (z+5) t = translate z t + 1/2 by
        unfold translate; push_cast; ring] at hh
      refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (phi_pair (translate z t)) 4) (by unfold M; positivity)).trans_eq ?_)
      unfold M
      rw [pow_succ _ (n+k),pow_succ _ n]
      ring
  exact fun n k S a U b => he n k S a U b 0 ⟨le_rfl,zero_le_one⟩

theorem coset_of_fourth {ρ : ℝ} (hρ : 0 < ρ) (hs : FourthMoment ρ) : CosetFourth ρ := by
  obtain ⟨D,hD,h⟩ := hs
  exact ⟨D,hD,coset_with hρ hD h⟩

end EvenPowerDigits
