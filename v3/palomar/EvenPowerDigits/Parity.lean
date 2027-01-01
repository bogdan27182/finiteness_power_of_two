module

public import EvenPowerDigits.Phi

@[expose] public section


/-! Impose the final parity condition by two characters. Centering at V
removes the constant phase from each congruence. -/

namespace EvenPowerDigits

open Finset

noncomputable def centered (j : ℕ) (V a : ℤ) (t : ℝ) (X : ℕ) :=
  e (((X:ℝ)-V)*(a+t) / 10^j)

theorem centered_norm (j : ℕ) (V a : ℤ) (t : ℝ) (S : Finset ℕ) :
    ‖∑ X ∈ S, centered j V a t X‖ = ‖∑ X ∈ S, e ((X:ℝ)*(a+t) / 10^j)‖ := by
  have he (X : ℕ) : centered j V a t X =
      e ((-(V:ℝ))*(a+t) / 10^j) * e ((X:ℝ)*(a+t) / 10^j) := by
    rw [centered, ← e_add]
    ring_nf
  simp_rw [he, ← mul_sum, norm_mul, norm_e, one_mul]

theorem linear_congr {j : ℕ} (V : ℤ) {a b : ℤ} (t : ℝ) (h : a ≡ b [ZMOD 5^j]) :
    linear j V a t = linear j V b t := by
  unfold linear
  rw [← centered_norm, ← centered_norm]
  congr 1
  apply sum_congr rfl
  intro X hX
  obtain ⟨k,hk⟩ := (mem_filter.mp hX).2
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp h
  have hx : (X:ℝ) - V = 2^j * k := by exact_mod_cast hk
  have hb : (b:ℝ) - a = 5^j * u := by exact_mod_cast hu
  have he : ((X:ℝ)-V)*(b+t)/10^j = ((X:ℝ)-V)*(a+t)/10^j + ((k*u:ℤ):ℝ) := by
    rw [hx,show (b:ℝ) = a + 5^j*u by linarith, show (10:ℝ) = 2*5 by norm_num,mul_pow]
    push_cast
    field_simp
    ring
  rw [centered,centered,he,e_add,e_int,mul_one]

private theorem half_char (k : ℤ) : 1 + e ((k:ℝ)/2) = if 2 ∣ k then 2 else 0 := by
  have h : e (1/2) = -1 := by
    rw [e, show 2*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
  split
  · rename_i h
    obtain ⟨a,rfl⟩ := h
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), e_int]
    norm_num
  · rename_i hn
    obtain ⟨a,ha⟩ : ∃ a : ℤ, k = 2*a+1 := ⟨k/2, by omega⟩
    rw [ha]
    push_cast
    rw [show (2*(a:ℝ)+1)/2 = (a:ℝ)+1/2 by ring,e_add,e_int,h]
    ring

private theorem parity_identity {j X : ℕ} {V : ℤ} (a : ℤ) (t : ℝ)
    (hx : (2:ℤ)^j ∣ (X:ℤ)-V) :
    centered (j+1) V a t X + centered (j+1) V (a + 5^(j+1)) t X =
      if (2:ℤ)^(j+1) ∣ (X:ℤ)-V then 2 * centered (j+1) V a t X else 0 := by
  obtain ⟨k,hk⟩ := hx
  have hx : (X:ℝ)-V = 2^j*k := by exact_mod_cast hk
  have he : centered (j+1) V (a + 5^(j+1)) t X =
      centered (j+1) V a t X * e ((k:ℝ)/2) := by
    unfold centered
    rw [← e_add]
    congr 1
    rw [hx, show (10:ℝ) = 2*5 by norm_num,mul_pow,pow_succ (2:ℝ)]
    push_cast
    field_simp
    ring
  rw [he,hk,pow_succ (2:ℤ)]
  simp only [mul_dvd_mul_iff_left (by positivity : (2:ℤ)^j ≠ 0)]
  have h := congrArg (fun z => centered (j+1) V a t X * z) (half_char k)
  split <;> rename_i hh
  · simp only [if_pos hh] at h
    linear_combination h
  · simp only [if_neg hh] at h
    linear_combination h

def coarse (j : ℕ) (V : ℤ) :=
  (words (j+1)).filter (fun X : ℕ => (2:ℤ)^j ∣ (X:ℤ)-V)

theorem parity_le (j : ℕ) (V a : ℤ) (t : ℝ) :
    2 * linear (j+1) V a t ≤
      ‖∑ X ∈ coarse j V, e ((X:ℝ)*(a+t) / 10^(j+1))‖ +
      ‖∑ X ∈ coarse j V, e ((X:ℝ)*(((a + 5^(j+1) : ℤ):ℝ)+t) / 10^(j+1))‖ := by
  have he : ∑ X ∈ coarse j V, (centered (j+1) V a t X +
        centered (j+1) V (a + 5^(j+1)) t X) =
      2 * ∑ X ∈ fiber (j+1) V, centered (j+1) V a t X := by
    rw [coarse,fiber, sum_filter,sum_filter,mul_sum]
    apply sum_congr rfl
    intro X _
    split
    · rename_i hx
      rw [parity_identity a t hx]
      split <;> simp
    · rename_i hx
      have hh : ¬ (2:ℤ)^(j+1) ∣ (X:ℤ)-V := fun hd =>
        hx ((pow_dvd_pow _ (Nat.le_succ j)).trans hd)
      rw [if_neg hh, mul_zero]
  rw [sum_add_distrib] at he
  have h := norm_add_le (∑ X ∈ coarse j V, centered (j+1) V a t X)
    (∑ X ∈ coarse j V, centered (j+1) V (a + 5^(j+1)) t X)
  rw [he,norm_mul,Complex.norm_ofNat,centered_norm,centered_norm,centered_norm] at h
  exact h

end EvenPowerDigits
