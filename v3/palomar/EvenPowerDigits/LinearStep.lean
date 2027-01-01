module

public import EvenPowerDigits.Parity

@[expose] public section


/-! A transfer step on the linear sums themselves. Separating the highest
digit leaves a shorter linear sum with the translated argument. -/

namespace EvenPowerDigits

open Finset

private theorem coarse_split (j : ℕ) (V : ℤ) (f : ℕ → ℂ) :
    ∑ X ∈ coarse j V, f X = ∑ x ∈ fiber j V, ∑ d ∈ range 5, f (x+10^j*d) := by
  have hw : words 1 = range 5 := by
    ext d
    simp [words,digit]
    omega
  rw [coarse,sum_filter,words_split,hw,fiber,sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [coarse_iff]
  split <;> simp

noncomputable def translate (z : ℤ) (t : ℝ) : ℝ := ((z:ℝ)+t)/10

private theorem coarse_transform (j : ℕ) (V L z : ℤ) (t : ℝ) :
    ‖∑ X ∈ coarse j V, e ((X:ℝ)*(((10*L+z:ℤ):ℝ)+t) / 10^(j+1))‖ =
      5 * |phi (translate z t)| * linear j V L (translate z t) := by
  have he (x d : ℕ) :
      e (((x+10^j*d:ℕ):ℝ)*(((10*L+z:ℤ):ℝ)+t)/10^(j+1)) =
      e ((d:ℝ)*translate z t) * e ((x:ℝ)*(L+translate z t)/10^j) := by
    have hh := e_int ((d:ℤ)*L)
    rw [← e_add, ← one_mul (e (_+_)), ← hh, ← e_add]
    unfold translate
    push_cast
    rw [pow_succ]
    congr 1
    field_simp
    ring
  rw [coarse_split]
  simp_rw [he, ← sum_mul, ← mul_sum]
  rw [norm_mul, digit_transform]
  rfl

theorem child_exists {a z : ℤ} (hz : a ≡ z [ZMOD 5]) (j : ℕ) :
    ∃ L : ℤ, 10*L+z ≡ a [ZMOD 5^(j+1)] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hz.symm
  obtain ⟨u,v,h⟩ := (Lift.prime5.coprime_iff_not_dvd.mpr (by decide : ¬(5:ℤ) ∣ 2)).symm.pow_right (n := j)
  refine ⟨u*k, Int.modEq_iff_dvd.mpr ⟨v*k, ?_⟩⟩
  rw [pow_succ]
  linear_combination hk - 5*k*h

theorem child_unique {j : ℕ} {a b z : ℤ}
    (h : 10*a+z ≡ 10*b+z [ZMOD 5^(j+1)]) : a ≡ b [ZMOD 5^j] := by
  have hh := Int.modEq_iff_dvd.mp (Int.ModEq.add_right_cancel' z h)
  rw [pow_succ', ← mul_sub, show (10:ℤ) = 5*2 by decide, mul_assoc,
    mul_dvd_mul_iff_left (by decide : (5:ℤ) ≠ 0)] at hh
  exact Int.modEq_iff_dvd.mpr
    ((Lift.prime5.coprime_iff_not_dvd.mpr (by decide : ¬(5:ℤ) ∣ 2)).pow_left.dvd_of_dvd_mul_left hh)

theorem linear_step {j : ℕ} {a z L R : ℤ} (V : ℤ) (t : ℝ)
    (hl : 10*L+z ≡ a [ZMOD 5^(j+1)]) (hr : 10*R+(z+5) ≡ a [ZMOD 5^(j+1)]) :
    linear (j+1) V a t ≤
      (5/2) * (|phi (translate z t)| * linear j V L (translate z t) +
        |phi (translate (z+5) t)| * linear j V R (translate (z+5) t)) := by
  obtain ⟨d,hd⟩ := (by decide : Odd (5:ℤ)).pow (n := j)
  have he : 10*L+z + 5^(j+1) = 10*(L+d)+(z+5) := by rw [pow_succ,hd]; ring
  have hR : L+d ≡ R [ZMOD 5^j] := by
    apply child_unique (z := z+5)
    rw [← he]
    exact (show 10*L+z + 5^(j+1) ≡ 10*L+z [ZMOD 5^(j+1)] by simp).trans (hl.trans hr.symm)
  have h := parity_le j V (10*L+z) t
  rw [he,coarse_transform,coarse_transform,linear_congr V _ hl,linear_congr V _ hR] at h
  linarith

end EvenPowerDigits
