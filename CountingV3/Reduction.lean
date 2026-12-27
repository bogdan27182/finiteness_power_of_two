module

public import CountingV3.Window

@[expose] public section


/-! Proposition 2.3 for both values of p. -/
namespace CountingV3
noncomputable section
open Real Filter Finset EvenPowerDigits EvenPowerDigits.Lift
open scoped Classical

variable {s l : ℕ}

theorem kernel_bound (hs : 0 < s) {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {D : ℤ} (B : ℤ) {C : Units5 s} (l J : ℕ)
    (hz : ∀ h W : ℕ, ¬ 5 ∣ W → (xi C h W:ℤ)*W*H ≡ 2^(2*s)*(4*D*h) [ZMOD 5^s]) :
    (∑ i ∈ range (5^(l-12)), ‖coeff (pairs s J) (phaseIndex s J D B) (2*s-1) i‖)
      ≤ (pairs s J).card + reciprocal s l J C * 5^l := by
  let f := fun i : ℕ => ‖coeff (pairs s J) (phaseIndex s J D B) (2*s-1) i‖
  have h : (∑ i ∈ Ico 1 (5^l), f i) ≤ reciprocal s l J C * 5^l :=
    fourier_bound hs hH B l J hz
  have h₀ : f 0 = (pairs s J).card := by simp [f,coeff,chi]
  rw [sum_Ico_eq_sub _ (Nat.one_le_pow _ _ (by decide)),sum_range_one,h₀] at h
  exact (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.sub_le l 12)))
    (f := f) (by intros; exact norm_nonneg _)).trans (by linarith)

theorem final_factor {A E F P Z : ℝ} (hA : 0 < A)
    (hP : 0 ≤ P) (h₁ : E ≤ 2*s)
    (h₂ : F * (5:ℝ)^(l-12) ≤ 8 * (Z + P * 5^l))
    (h₃ : Z ≤ A^2 * 2.500001^(2*s)) (hl : 12 ≤ l) :
    E+F ≤ (2+8*5^12*(A^2+1))*((s:ℝ)+2.500001^(2*s)/5^l+P) := by
  let M := (2.500001:ℝ)^(2*s) / 5^l
  have hf : F ≤ (8*5^12) * (A^2 * M + P) := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (5:ℝ)^l)).mp
    have hh := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (5:ℝ)^12)
    rw [mul_assoc F,← pow_add,Nat.sub_add_cancel hl] at hh
    calc
      _ ≤ 8 * (A^2 * 2.500001^(2*s) + P * 5^l) * 5^12 := by
        exact hh.trans (by gcongr)
      _ = _ := by unfold M; field_simp
  have hM : 0 ≤ M := by unfold M; positivity
  change E+F ≤ (2+8*5^12*(A^2+1))*((s:ℝ)+M+P)
  have hc : A^2*M + P ≤ (A^2+1)*((s:ℝ)+M+P) := by
    nlinarith only [hM,Nat.cast_nonneg (α := ℝ) s,
      mul_nonneg (sq_nonneg A) hP,mul_nonneg (sq_nonneg A) (Nat.cast_nonneg (α := ℝ) s)]
  linarith only [hf,h₁,hc,hM,hP]

theorem transfer {p : ℝ} (hp : 3 ≤ p) (hp' : p ≤ 4) : Transfer p := by
  obtain ⟨A,hA,hpair⟩ := pair_count
  refine ⟨2+8*5^12*(A^2+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((5:ℝ)^84)] with X hx
  obtain ⟨hs,hl,hN⟩ := geometry hp hp' hx
  let s := t p X
  let l := L p X
  obtain ⟨H,hh,hH⟩ := period_unit hs
  obtain ⟨perm,hperm⟩ := coefficient_perm hs hh
  refine ⟨perm,?_⟩
  intro T hT u a m b ha ha' hm hu
  have ha₅ : ¬ (5:ℤ) ∣ a := by exact_mod_cast ha'
  obtain ⟨D,_,hD⟩ := inverse ha₅ (2*s-1) (by unfold s; omega)
  have hd : (D : ZMod (5^s))*u.val = 1 := by
    rw [← hu]
    have he := (int_cast (s := s)).mpr
      (hD.of_dvd (pow_dvd_pow _ (show s ≤ 2*s-1 by unfold s; omega)))
    push_cast at he
    exact he
  obtain ⟨B,hB⟩ := late_count hs hm (by positivity : 0 < (5:ℕ)^(l-12)) hN b hD hT
  have hF := hB.trans (mul_le_mul_of_nonneg_left
    (kernel_bound hs hH B l (shift T) (hperm u D hd)) (by norm_num))
  rw [Nat.cast_pow,Nat.cast_ofNat] at hF
  rw [← card_filter_add_card_filter_not (early s a b),Nat.cast_add]
  have hE : (((hits (2*s) X a m b T).filter (early s a b)).card:ℝ) ≤ 2*s := by
    exact_mod_cast early_count ha s m X b T
  exact final_factor hA
    (reciprocal_nonneg _ _ _ _) hE hF (hpair _ _) hl

end
end CountingV3
