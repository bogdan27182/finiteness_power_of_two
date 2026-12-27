module

public import CountingV3.AliasMoment
public import CountingV3.Correlations

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j r h k : ℕ}

theorem mix_zero (f : R5 r → R5 h → ℝ) :
    mix 0 f ^ 2 = av (fun y => ∑ b, (f y b)^2) := by
  simp [mix_sq,kept]

theorem sum_pack (f : R5 (i+j) → ℝ) :
    ∑ a, f a = ∑ a : R5 i, ∑ u : R5 j, f (pack a u) := by
  have hh := av_pack (i := i) (j := j) f
  simp only [av,← sum_div,div_div,pow_add (5:ℝ),mul_comm ((5:ℝ)^j)] at hh
  exact (div_left_inj' (by positivity)).mp hh

theorem mix_split (f : R5 (i+r) → R5 (j+h) → ℝ) :
    mix 0 f = mix 0 (fun (y : R5 i) (b : R5 j) =>
      mix 0 (fun (t : R5 r) (u : R5 h) => f (pack y t) (pack b u))) := by
  apply (sq_eq_sq₀ (mix_nn ..) (mix_nn ..)).mp
  rw [mix_zero,mix_zero,av_pack (i := i) (j := r)]
  congr 1
  funext y
  simp_rw [mix_zero,← av_sum]
  exact congrArg av (funext fun t => sum_pack (i := j) (j := h) _)

theorem mix_mono {f g : R5 r → R5 h → ℝ} (hf : ∀ a b, 0 ≤ f a b)
    (h : ∀ a b, f a b ≤ g a b) : mix 0 f ≤ mix 0 g := by
  rw [← sq_le_sq₀ (mix_nn ..) (mix_nn ..),mix_zero,mix_zero]
  exact av_mono fun a => sum_le_sum fun b _ => pow_le_pow_left₀ (hf ..) (h ..) _

theorem mix_scale (f : R5 r → R5 h → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mix 0 (fun a b => c*f a b) = c*mix 0 f := by
  apply (sq_eq_sq₀ (mix_nn ..) (mul_nonneg hc (mix_nn ..))).mp
  rw [mix_zero,mul_pow,mix_zero]
  simp_rw [mul_pow,← mul_sum,av_mul]

theorem mix_pieces {α : Type} (t : Finset α) (w : α → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (F : α → R5 r → R5 h → ℝ) {B : ℝ} (hf : ∀ i ∈ t, mix 0 (F i) ≤ B) :
    mix 0 (fun a b => ∑ i ∈ t, w i * F i a b) ≤ B * (∑ i ∈ t, w i) := by
  refine (mix_sum ..).trans ?_
  rw [mul_comm,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [mix_scale _ (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)

theorem mix_subgroup (f : R5 r → R5 (k+h) → ℝ) :
    mix k f = mix 0 (fun (a : R5 r) (b : R5 h) => f a (pack (0:R5 k) b)) := by
  apply (sq_eq_sq₀ (mix_nn ..) (mix_nn ..)).mp
  rw [mix_sq,mix_zero]
  congr 1
  funext a
  symm
  refine sum_bij (fun b _ => pack (0:R5 k) b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    simp [kept,pack_val]
  · intro u _ v _ h
    have hh := congrArg ZMod.val h
    rw [pack_val,pack_val,add_right_inj,mul_right_inj' (by positivity)] at hh
    exact ZMod.val_injective _ hh
  intro b hb
  obtain ⟨q,hq⟩ := (mem_filter.mp hb).2
  have ht := b.val_lt
  rw [hq,pow_add] at ht
  have hq' := (Nat.mul_lt_mul_left (by positivity : 0 < 5^k)).mp ht
  refine ⟨q,mem_univ _,ZMod.val_injective _ ?_⟩
  rw [pack_val,ZMod.val_zero,zero_add,ZMod.val_cast_of_lt hq',hq]

end
end CountingV3.Projected
