module

public import CountingV3.SampleNorm

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {N K T : ℕ} [NeZero N] {L E : ℝ} {f : ℝ → ℂ}

def values (N : ℕ) [NeZero N] (f : ℝ → ℂ) (x : ℝ) (a : ZMod N) :=
  f ((x+a.val)/N)

theorem vals (hp : Function.Periodic f 1) (N : ℕ) [NeZero N] (x : ℝ) (a : ℤ) :
    values N f x a = f ((x+a)/N) := by
  let z := (a:ZMod N)
  have he : (a:ZMod N) = (z.val:ℤ) := by simp [z]
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff ..).mp he).dvd
  have hh : (z.val:ℝ)-a = N*k := by exact_mod_cast hk
  have := npos (N := N)
  have he' : (x+z.val)/N = (x+a)/N+(k:ℝ) := by field_simp; linarith
  rw [values,he']
  simpa [zsmul_eq_mul] using (hp.zsmul k) ((x+a)/N)

theorem translate (hp : Function.Periodic f 1) (x : ℝ) (ξ : ZMod N) :
    ‖dft (values N f x) ξ‖ = ‖dft (values N f (Int.fract x)) ξ‖ := by
  have he : values N f x = fun a => values N f (Int.fract x) ((⌊x⌋:ZMod N)+a) := by
    funext a
    rw [show (⌊x⌋:ZMod N)+a = ↑(⌊x⌋+(a.val:ℤ)) by simp,vals hp]
    unfold values Int.fract
    push_cast
    ring_nf
  rw [he,shift,norm_mul,show ∀ z : ZMod N, ‖ch z‖ = 1 from fun _ => norm_e _,mul_one]

theorem difference (hp : Function.Periodic f 1)
    (hd : ∀ x y, ‖f x - f y‖ ≤ L*|x-y|) (a : ZMod N) :
    ‖diff (values N f 0) a‖ ≤ L/N := by
  have := npos (N := N)
  rw [diff,show 1+a = ↑(1+(a.val:ℤ)) by simp,vals hp,values]
  refine (hd ..).trans ?_
  push_cast
  rw [← sub_div,show (0+(a.val:ℝ))-(0+(1+a.val)) = -1 by ring,
    abs_div,abs_neg,abs_one,abs_of_pos this,mul_one_div]

def Controls (N : ℕ) [NeZero N] (f : ℝ → ℂ) (B : ℝ) :=
  ∃ u : ZMod N → ℝ, (∀ ξ, 0 ≤ u ξ) ∧ (∑ ξ, u ξ) ≤ B ∧
    ∀ x ξ, ‖dft (values N f x) ξ‖ ≤ u ξ

theorem control (hk : 0 < K) (ht : 0 < T) (hn : N = K*T^2) (hl : 0 ≤ L)
    (he : 0 ≤ E) (hp : Function.Periodic f 1) (hf : ∀ x, ‖f x‖ ≤ E)
    (hd : ∀ x y, ‖f x - f y‖ ≤ L*|x-y|) :
    Controls N f (T*E + L/T + L/T) := by
  let F (x : ℝ) := dft (values N f x)
  have hn' := npos (N := N)
  have hc : Continuous f := by
    refine LipschitzWith.continuous (K := ⟨L,hl⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm,Real.dist_eq]
    exact hd ..
  have h (x y : ℝ) : ∑ ξ, ‖F x ξ - F y ξ‖^2 ≤ (L/N*|x-y|)^2 := by
    unfold F
    simp_rw [← sub]
    apply dft_bound
    intro a
    refine (hd ..).trans ?_
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hn']
    exact le_of_eq (by ring)
  have hex (i : ZMod N) : ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ x, ‖F x i‖ ≤ ‖F t i‖ := by
    have hh : Continuous (fun x => ‖F x i‖) := by
      unfold F dft values
      fun_prop
    obtain ⟨t,htt,htt'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hh.continuousOn
    exact ⟨t,htt,fun x => (translate hp x i).le.trans
      (htt' (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))⟩
  choose t htt htt' using hex
  obtain ⟨U,hu,hU,hg⟩ := variation F (by positivity) h (univ.image t) 0 zero_le_one
    (fun z hz => by obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact htt i)
  refine ⟨fun i => ‖F 0 i‖+U i,fun i => add_nonneg (norm_nonneg _) (hu i),?_,
    fun x i => (htt' i x).trans ?_⟩
  · rw [sum_add_distrib]
    rw [sub_zero,mul_one] at hU
    exact add_le_add (bound_l1 hk ht hn hl he (fun a => hf _) (difference hp hd))
      (sum_l1 ht (by rw [hn]; exact Nat.le_mul_of_pos_left _ hk) hl hU)
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl
    (by rw [norm_sub_rev]; exact hg _ (mem_image_of_mem t (mem_univ i)) i))

end
end CountingV3.Projected.Sample
