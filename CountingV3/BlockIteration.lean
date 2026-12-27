module

public import CountingV3.EndBlock

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j r h : ℕ}

theorem sum_join (f : R5 (i+j) → ℝ) :
    ∑ a, f a = ∑ a : R5 i, ∑ u : R5 j, f (join a u) := by
  have hh := av_join (i := i) (j := j) f
  simp only [av,← sum_div,div_div,pow_add (5:ℝ),mul_comm ((5:ℝ)^j)] at hh
  exact (div_left_inj' (by positivity)).mp hh

theorem mix_join_split (f : R5 (i+r) → R5 (j+h) → ℝ) :
    mix 0 f = mix 0 (fun (y : R5 i) (b : R5 j) =>
      mix 0 (fun (t : R5 r) (u : R5 h) => f (join y t) (join b u))) := by
  apply (sq_eq_sq₀ (mix_nn ..) (mix_nn ..)).mp
  rw [mix_zero,mix_zero,av_join (i := i) (j := r)]
  congr 1
  funext y
  simp_rw [mix_zero,← av_sum]
  exact congrArg av (funext fun t => sum_join (i := j) (j := h) _)

/-- An expansion by positive sums and rows of the affine block estimate.
The index c records the mass outside the three factors. The first
incomplete block may be paid for explicitly with `initial`. -/
inductive Expands : ∀ {r h : ℕ}, (R5 r → R5 h → ℝ) → ℝ → Prop where
  | last {r : ℕ} (f : R5 r → R5 0 → ℝ) (hf : Last f) : Expands f 1
  | sum {r h n : ℕ} (f : R5 r → R5 h → ℝ) (g : Fin n → R5 r → R5 h → ℝ)
      (w d : Fin n → ℝ) (c : ℝ)
      (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i)
      (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ ∑ i, w i * g i a b)
      (hc : ∑ i, w i*d i ≤ c)
      (children : ∀ i, Expands (g i) (d i)) : Expands f c
  | step {r h u : ℕ} (f : R5 (u+r) → R5 (u+h) → ℝ) (row : Row u)
      (c : ℝ) (hc : 0 ≤ c)
      (children : ∀ a b : R5 u,
        Expands (fun (t : R5 r) (v : R5 h) => f (join a t) (join b v)) (c * row.entry a b)) :
      Expands f c
  | initial {r h u : ℕ} (f : R5 (u+r) → R5 (u+h) → ℝ) (c : ℝ) (hc : 0 ≤ c)
      (children : ∀ a b : R5 u,
        Expands (fun (t : R5 r) (v : R5 h) => f (join a t) (join b v)) c) :
      Expands f (c * √((5:ℝ)^u))

theorem iterated (data : LiftData) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {r h : ℕ} {f : R5 r → R5 h → ℝ} {c : ℝ}, Expands f c →
      mix 0 f ≤ C * factorRate r h * c := by
  obtain ⟨C,hC,h⟩ := last_bound data
  have hp := zero_lt_one.trans_le hC
  have he (r h u : ℕ) : factorRate (u+r) (u+h) = factorRate r h * 3.27045^(2*u) := by
    rw [factorRate,factorRate,Nat.add_sub_add_left,mul_add,pow_add _ (2*u)]
    ring
  refine ⟨C,hC,?_⟩
  intro r h₀ f c hf
  induction hf with
  | last f hf => rw [mul_one]; exact h _ f hf
  | @sum r h n f g w d c hw hd hf hc _ ih =>
    refine (mix_mono (fun a b => (hf a b).1) (fun a b => (hf a b).2)).trans
      ((mix_sum ..).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by unfold factorRate; positivity))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mix_scale _ (hw i),mul_left_comm (C * factorRate r h)]
    exact mul_le_mul_of_nonneg_left (ih i) (hw i)
  | @step r h u f t c hc _ ih =>
    rw [mix_join_split (i := u) (j := u),he]
    have hl : 0 ≤ C * factorRate r h * c := by unfold factorRate; positivity
    refine (mix_mono (g := fun a b => C * factorRate r h * c * t.entry a b)
      (fun a b => mix_nn ..) (fun a b => (ih a b).trans (le_of_eq (by ring)))).trans ?_
    rw [mix_scale _ hl]
    exact (mul_le_mul_of_nonneg_left t.bound hl).trans (le_of_eq (by ring))
  | @initial r h u f c hc _ ih =>
    let L := C * factorRate r h * c
    have hl : 0 ≤ L := by unfold L factorRate; positivity
    rw [mix_join_split (i := u) (j := u),he]
    refine (mix_mono (fun a b => mix_nn ..) ih).trans ?_
    have hh : mix 0 (fun (_ _ : R5 u) => L) = L * √((5:ℝ)^u) := by
      apply (sq_eq_sq₀ (mix_nn ..) (by positivity)).mp
      rw [mix_zero,mul_pow L (√((5:ℝ)^u)),Real.sq_sqrt (by positivity)]
      simp [ZMod.card,av_const,mul_comm]
    rw [hh]
    have hx : 1 ≤ (3.27045:ℝ)^(2*u) := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ L * √((5:ℝ)^u)) hx).trans
      (le_of_eq (by unfold L; ring))

end
end CountingV3.Projected
