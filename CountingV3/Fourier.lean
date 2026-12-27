module

public import CountingV3.Reciprocal

@[expose] public section


namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits EvenPowerDigits.Lift
open scoped Classical

variable {s J W V U : ℕ}

def phaseIndex (s J : ℕ) (D b : ℤ) (r : Pair) : ℤ :=
  D * ((idx s J r:ℤ)-b)

theorem e_congr {a b : ℤ} (h : a ≡ b [ZMOD 10^s]) :
    e ((a:ℝ) / 10^s) = e ((b:ℝ) / 10^s) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  rw [show b = a + 10^s*k by omega]
  push_cast
  rw [add_div,mul_div_cancel_left₀ _ (by positivity),e_add,e_int,mul_one]

theorem phase_diff (hs : 0 < s) (hv : (⟨W,V⟩ : Pair) ∈ pairs s J)
    (hu : (⟨W,U⟩ : Pair) ∈ pairs s J)
    {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {D : ℤ} (b : ℤ) {z h : ℕ} (hz : (z:ℤ)*W*H ≡ 2^(2*s)*(4*D*h) [ZMOD 5^s]) :
    chi (2*s-1) (phaseIndex s J D b ⟨W,V⟩*h) / chi (2*s-1) (phaseIndex s J D b ⟨W,U⟩*h) =
    e ((z:ℝ)*V/10^s) / e ((z:ℝ)*U/10^s) := by
  have aux {a c : ℕ} (ha : (⟨W,a⟩ : Pair) ∈ pairs s J) (hc : (⟨W,c⟩ : Pair) ∈ pairs s J)
      (hle : idx s J ⟨W,c⟩ ≤ idx s J ⟨W,a⟩) :
      e ((phaseIndex s J D b ⟨W,a⟩ * (h:ℤ) : ℤ) / (5:ℝ)^(2*s-1) -
        (phaseIndex s J D b ⟨W,c⟩ * (h:ℤ) : ℤ) / (5:ℝ)^(2*s-1)) =
      e ((z:ℝ)*a/10^s - (z:ℝ)*c/10^s) := by
    obtain ⟨k,hk⟩ := index_diff hs ha hc hle
    have he := e_congr (link hs ha hc hH hk hz)
    push_cast at he
    conv_rhs => rw [← sub_div,← mul_sub,he]
    unfold phaseIndex
    rw [hk, show 2*s-1 = (s-1)+s by omega]
    unfold period
    push_cast
    rw [pow_add,show (10:ℝ) = 2*5 by norm_num,mul_pow]
    congr 1
    field_simp
    ring
  unfold chi
  rcases le_total (idx s J ⟨W,U⟩) (idx s J ⟨W,V⟩) with hle|hle
  · rw [← e_sub,← e_sub]
    exact aux hv hu hle
  · have hh := aux hu hv hle
    rw [e_sub,e_sub] at hh
    simpa using congrArg (fun z : ℂ => z⁻¹) hh

theorem same_norm {α : Type} (S : Finset α) (f g : α → ℂ)
    (hf : ∀ a, ‖f a‖ = 1) (hg : ∀ a, ‖g a‖ = 1)
    (hh : ∀ a ∈ S, ∀ b ∈ S, f a/f b = g a/g b) :
    ‖∑ a ∈ S, f a‖ = ‖∑ a ∈ S, g a‖ := by
  rcases S.eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  have he := congrArg norm (sum_congr rfl fun a ha => hh a ha b hb)
  simpa only [← sum_div,norm_div,hf,hg,div_one] using he

theorem inner_norm (hs : 0 < s) {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {D : ℤ} (b : ℤ) {C : Units5 s} (h : ℕ) (hw : W ∈ lowerWords s (J % 10^s))
    (hz : (xi C h W:ℤ)*W*H ≡ 2^(2*s)*(4*D*h) [ZMOD 5^s]) :
    ‖∑ V ∈ upper s J W, chi (2*s-1) (phaseIndex s J D b ⟨W,V⟩*h)‖ =
      ‖transform s (upperCarry s W - ↑(J / 10^s)) (C.val*h*(W : ZMod (5^s))⁻¹)‖ := by
  exact same_norm (upper s J W) _ (fun V => e ((xi C h W:ℝ)*V/10^s))
    (fun _ => norm_chi _ _) (fun _ => norm_e _)
    (fun _ hv _ hu => phase_diff hs (mem_sigma.mpr ⟨hw,hv⟩) (mem_sigma.mpr ⟨hw,hu⟩) hH b hz)

theorem fourier_bound (hs : 0 < s) {H : ℤ} (hH : (2:ℤ)^period s = 1+5^s*H)
    {D : ℤ} (b : ℤ) {C : Units5 s} (l J : ℕ)
    (hz : ∀ h W : ℕ, ¬ 5 ∣ W → (xi C h W:ℤ)*W*H ≡ 2^(2*s)*(4*D*h) [ZMOD 5^s]) :
    (∑ h ∈ Ico 1 (5^l:ℕ), ‖coeff (pairs s J) (phaseIndex s J D b) (2*s-1) h‖) ≤
      reciprocal s l J C * 5^l := by
  rw [reciprocal,div_mul_cancel₀ _ (by positivity)]
  refine sum_le_sum fun h _ => ?_
  rw [coeff,pairs,sum_sigma]
  refine (norm_sum_le _ _).trans (sum_le_sum fun W hw => ?_)
  exact (inner_norm hs hH b h hw (hz h W (mem_filter.mp hw).2)).le

theorem pair_count : ∃ A : ℝ, 0 < A ∧ ∀ s J : ℕ,
    ((pairs s J).card:ℝ) ≤ A^2 * 2.500001^(2*s) := by
  obtain ⟨A,hA,h⟩ := carry_bound
  refine ⟨A,hA,fun s J => ?_⟩
  have hw : ((lowerWords s (J % 10^s)).card:ℝ) ≤ A*2.500001^s :=
    le_trans (Nat.cast_le.mpr ((card_filter_le _ _).trans card_image_le)) (h _ _)
  rw [pairs,card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _W ∈ lowerWords s (J % 10^s), A * 2.500001^s :=
      sum_le_sum fun W _ => h _ _
    _ = (lowerWords s (J % 10^s)).card • (A * 2.500001^s) := sum_const _
    _ ≤ _ := by
      rw [nsmul_eq_mul,mul_comm 2 s,pow_mul,← mul_pow,sq]
      exact mul_le_mul_of_nonneg_right hw (by positivity)

end
end CountingV3
