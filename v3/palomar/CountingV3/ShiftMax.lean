module

public import CountingV3.Spectral

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Section 5. Bound the coordinatewise maximum over shifts by finite
variation in Euclidean norm. This avoids differentiation at the zeros
of the digit product. -/

variable {α : Type} [Fintype α] {s : ℕ}

theorem sq_add {f g : α → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 ≤ a^2) (hg : ∑ i, g i ^ 2 ≤ b^2) :
    ∑ i, (f i+g i)^2 ≤ (a+b)^2 := by
  have he := (Real.sum_mul_le_sqrt_mul_sqrt univ f g).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha,hf⟩) (Real.sqrt_le_iff.mpr ⟨hb,hg⟩)
       (by positivity) ha)
  simp_rw [show ∀ x y : ℝ, (x+y)^2 = x^2+y^2+2*(x*y) from fun x y => by ring,
    sum_add_distrib,← mul_sum]
  linarith only [hf,hg,he]

theorem variation (F : ℝ → α → ℂ) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ x y : ℝ, ∑ i, ‖F x i - F y i‖^2 ≤ (L*|x-y|)^2)
    (S : Finset ℝ) (z : ℝ) (hz : z ≤ 1) (hs : ∀ x ∈ S, z ≤ x ∧ x ≤ 1) :
    ∃ U : α → ℝ, (∀ i, 0 ≤ U i) ∧ (∑ i, U i^2) ≤ (L*(1-z))^2 ∧
      ∀ x ∈ S, ∀ i, ‖F x i-F z i‖ ≤ U i := by
  induction S using Finset.induction_on_min generalizing z with
  | empty => exact ⟨fun _ => 0,fun _ => le_rfl,by simp [sq_nonneg],by simp⟩
  | insert x S hx ih =>
    simp only [forall_mem_insert] at hs
    obtain ⟨⟨hlx,hux⟩,hh⟩ := hs
    obtain ⟨U,hu,hU,hg⟩ := ih x hux (fun t ht => ⟨(hx t ht).le,(hh t ht).2⟩)
    have he := h x z
    rw [abs_of_nonneg (sub_nonneg.mpr hlx)] at he
    refine ⟨fun i => U i + ‖F x i-F z i‖,fun i => add_nonneg (hu i) (norm_nonneg _),?_,?_⟩
    · exact (sq_add (mul_nonneg hl (sub_nonneg.mpr hux))
        (mul_nonneg hl (sub_nonneg.mpr hlx)) hU he).trans (le_of_eq (by ring))
    intro t ht i
    rcases mem_insert.mp ht with rfl|ht
    · exact le_add_of_nonneg_left (hu i)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F x i) _).trans (add_le_add (hg t ht i) le_rfl)

theorem shift_frac (s : ℕ) (x : ℝ) (ξ : R5 s) :
    ‖ft (phi s x) ξ‖ = ‖ft (phi s (Int.fract x)) ξ‖ := by
  have he : phi s x = fun a => phi s (Int.fract x) ((⌊x⌋:R5 s)+a) := by
    funext a
    have hp : Function.Periodic (liftAbs s) (5^s) :=
      fun z => by simpa using lift_add s z 1
    let u := (⌊x⌋:R5 s)
    have hu : (↑(5^s:ℕ):ℤ) ∣ (u.val:ℤ)-⌊x⌋ :=
      ((ZMod.intCast_eq_intCast_iff ⌊x⌋ (u.val:ℤ) _).mp
        (by rw [Int.cast_natCast,ZMod.natCast_zmod_val] : (⌊x⌋:R5 s) = (u.val:ℤ))).dvd
    obtain ⟨k,hk⟩ := hu
    have hh : (u.val:ℝ)-⌊x⌋ = 5^s*k := by exact_mod_cast hk
    rw [phi_add,phi,phi,← hp.sub_zsmul_eq (-k),zsmul_eq_mul,Int.cast_neg]
    congr 1
    unfold Int.fract
    change _ = _ + (u.val:ℝ) + _
    linarith
  rw [he,ft_shift,norm_mul,char_norm,mul_one]

theorem max_energy {B d : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ B)
    (h : ∀ s x, N 2 (phi s x) ≤ B*d^s) (s : ℕ) :
    ∃ A : R5 s → ℝ, (∀ x ξ, ‖ft (phi s x) ξ‖ ≤ A ξ) ∧
      (∑ ξ, A ξ^2) ≤ ((2+cost 1)*B*d^s)^2 := by
  let F := fun x => ft (phi s x)
  let L := (1+cost 1)*B*d^s
  have hc := cost_nonneg 1
  have hd' := zero_lt_one.trans_le hd
  have hb' := zero_lt_one.trans_le hb
  have hl : 0 ≤ L := by unfold L; positivity
  have he (x y : ℝ) : ∑ i, ‖F x i-F y i‖^2 ≤ (L*|x-y|)^2 := by
    unfold F
    simp_rw [← ft_sub]
    rw [energy]
    have hm := (N_sq (f := diff s x y) (fun _ => abs_nonneg _) (by positivity)).mp
      (step_diff hd hb h x y)
    simpa only [diff,sq_abs] using hm
  have hex (i : R5 s) : ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖F x i‖ ≤ ‖F t i‖ := by
    have hf : Continuous (fun x => ‖F x i‖) := by
      unfold F ft phi liftAbs digitProduct e
      fun_prop
    obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf.continuousOn
    exact ⟨t,ht,fun x => (shift_frac _ x i).le.trans
      (ht' (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))⟩
  choose t ht ht' using hex
  obtain ⟨U,hu,hU,hg⟩ := variation F hl he (univ.image t) 0 zero_le_one
    (fun z hz => by obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact ht i)
  refine ⟨fun i => ‖F 0 i‖+U i,fun x i => (ht' i x).trans ?_,?_⟩
  · exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl
      (by rw [norm_sub_rev]; exact hg _ (mem_image_of_mem t (mem_univ i)) i))
  have h₀ : ∑ i, ‖F 0 i‖^2 ≤ (B*d^s)^2 := by
    rw [energy]
    exact (N_sq (pos s 0) (by positivity)).mp (h s 0)
  rw [sub_zero,mul_one] at hU
  exact (sq_add (by positivity) hl h₀ hU).trans (le_of_eq (by unfold L; ring))

end
end CountingV3.Slope
