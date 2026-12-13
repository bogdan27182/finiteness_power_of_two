import EvenPowerDigits.Characters

/-! Quadratic expansion along a progression and the substitution after completion. -/

namespace EvenPowerDigits.Lift

open Finset

private theorem scale_phase {m s q v : ℕ} (hm : 2*s+(v+q) ≤ m)
    (U : ℤ) (t : ℕ) :
    e (((5^v * U : ℤ) : ℝ) * (2^(m+period s*t) / 10^(2*s+(v+q)))) =
    chi (2*s+q) ((2^(m-(2*s+(v+q))) * U) * ((2:ℤ)^period s)^t) := by
  unfold chi
  congr 1
  let b := 2*s+(v+q)
  have he : (2:ℝ)^m = 2^b * 2^(m-b) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  push_cast
  rw [pow_add (2:ℝ) m, he, pow_mul (2:ℝ) (period s), show (10:ℝ) = 2*5 by norm_num,
    mul_pow, show (5:ℝ)^(2*s+(v+q)) = 5^v * 5^(2*s+q) by
      rw [← pow_add, show v+(2*s+q) = 2*s+(v+q) by omega]]
  unfold b
  field_simp

private theorem binomial_phase {s q : ℕ} (hq : q ≤ s) (K H : ℤ) (t : ℕ) :
    chi (2*s+q) (K * (1+5^s*H)^t) =
      chi (2*s+q) K * chi (s+q) (K*H*t) * chi q (K*H^2*tri t) := by
  obtain ⟨r,hr⟩ := expansion (5^s*H) t
  have he : K * (1+5^s*H)^t ≡
      K + 5^s*(K*H*t) + 5^(2*s)*(K*H^2*tri t) [ZMOD 5^(2*s+q)] := by
    symm
    rw [Int.modEq_iff_dvd, hr]
    obtain ⟨u,hu⟩ := pow_dvd_pow (5:ℤ) (show 2*s+q ≤ s*3 by omega)
    rw [pow_mul] at hu
    refine ⟨K*H^3*r*u, ?_⟩
    rw [show 2*s = s*2 by omega, pow_mul]
    rw [show s*2+q = 2*s+q by omega]
    linear_combination K*H^3*r*hu
  rw [chi_congr he, chi_add, chi_add, chi_shift]
  have hx : chi (2*s+q) (5^s*(K*H*t)) = chi (s+q) (K*H*t) := by
    rw [show 2*s+q = s+(s+q) by omega, chi_shift]
  rw [hx]

/-- At the higher precision all terms beyond degree two vanish. The free
linear phase includes the linear term in the binomial coefficient. -/
theorem phase {s w v m : ℕ} (hws : w ≤ s) (hv : v < w) (hm : 2*s+w ≤ m)
    {H U : ℤ} (hH : ¬5 ∣ H) (hU : ¬5 ∣ U) (hp : (2:ℤ)^period s = 1+5^s*H) :
    ∃ (c : ℂ) (β : ℝ) (A : ℤ), ‖c‖ = 1 ∧ ¬5 ∣ A ∧ ∀ t : ℕ,
      e (((5^v * U : ℤ) : ℝ) * (2^(m+period s*t) / 10^(2*s+w))) =
      c * (e (β*t) * chi (w-v) (A*(t:ℤ)^2)) := by
  let q := w-v
  let K := (2:ℤ)^(m-(2*s+w))*U
  have hK : ¬5 ∣ K := unit_mul (unit_two _) hU
  obtain ⟨I,hI,hI2⟩ := inverse (by decide : ¬ (5:ℤ) ∣ 2) q (by unfold q; omega)
  let A := K*H^2*I
  refine ⟨chi (2*s+q) K, (K:ℝ)*H / 5^(s+q) - (A:ℝ)/5^q, A, norm_chi _ _,
    unit_mul (unit_mul hK (unit_pow hH 2)) hI, fun t => ?_⟩
  have htri : K*H^2*tri t ≡ -(A*t) + A*(t:ℤ)^2 [ZMOD 5^q] := by
    have hh := (hI2.mul_right (tri t)).symm.mul_left (K*H^2)
    rw [one_mul,mul_assoc I,tri_eq] at hh
    exact hh.trans (by unfold A Int.ModEq; congr 1; ring)
  have he := scale_phase (s := s) (q := q) (v := v) (m := m)
    (by unfold q; omega) U t
  rw [Nat.add_sub_of_le hv.le, hp] at he
  rw [he, binomial_phase (show q ≤ s by unfold q; omega), chi_congr htri, chi_add]
  change chi (2*s+q) K * chi (s+q) (K*H*t) *
    (chi q (-(A*t)) * chi q (A*(t:ℤ)^2)) = _
  rw [mul_assoc, ← mul_assoc (chi (s+q) _)]
  congr 2
  unfold chi
  rw [← e_add]
  push_cast
  ring_nf

theorem completed_on {w q : ℕ} (hq : q ≤ w) (S : Finset ℕ) (V L A a : ℤ) :
    ∃ B : ℤ,
      ‖∑ X ∈ S,
        chi w (a * param w L V X) * chi q (A*(param w L V X : ℤ)^2)‖ =
      ‖∑ x ∈ S, chi q (A*L^2*(x:ℤ)^2) * chi w (B*x)‖ := by
  let b := -2*A*L^2*V
  let B := a*L + 5^(w-q)*b
  let c := chi w (-(a*L*V)) * chi q (A*L^2*V^2)
  have hc : ‖c‖ = 1 := by simp [c]
  refine ⟨B,?_⟩
  rw [← one_mul ‖∑ x ∈ S, chi q (A*L^2*(x:ℤ)^2) * chi w (B*x)‖, ← hc, ← norm_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro X _
  have he := param_congr w L V X
  rw [chi_congr (he.mul_left a), chi_congr (((he.of_dvd (pow_dvd_pow 5 hq)).pow 2).mul_left A)]
  have he' : chi w (B*X) = chi w (a*L*X) * chi q (b*X) := by
    unfold B
    rw [add_mul, mul_assoc (5^(w-q) : ℤ), chi_add]
    have h := chi_shift (w-q) q (b*X)
    rw [Nat.sub_add_cancel hq] at h
    rw [h]
  rw [he', show a*(L*((X:ℤ)-V)) = -(a*L*V) + a*L*X by ring,
    show A*(L*((X:ℤ)-V))^2 = A*L^2*V^2 + A*L^2*X^2 + b*X by unfold b; ring,
    chi_add, chi_add, chi_add]
  unfold c
  ring

theorem completed {w q : ℕ} (hq : q ≤ w) (V L A a : ℤ) :
    ∃ B : ℤ,
      ‖∑ X ∈ fiber w V,
        chi w (a * param w L V X) * chi q (A*(param w L V X : ℤ)^2)‖ =
      ‖quadratic w q V (A*L^2) B‖ := by
  exact completed_on hq (fiber w V) V L A a

end EvenPowerDigits.Lift
