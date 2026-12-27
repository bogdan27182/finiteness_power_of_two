import CountingV3.BlockNorm

namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {r h : ℕ}

def factorRate (r h : ℕ) :=
  (2.500001 * √2.56365)^(r-h) * 3.27045^(2*h)

/-- At the end of the expansion only the word and the first lift remain. -/
def Last (f : R5 r → R5 0 → ℝ) :=
  ∃ (c : ℤ) (x : ℕ → ℝ) (e : ℕ → Equiv.Perm (R5 r)),
    ∀ a b, 0 ≤ f a b ∧ f a b ≤ ∑ v ∈ fiber r c, phi r (x v) (e v a)

theorem last_bound (data : LiftData) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ r : ℕ, ∀ f : R5 r → R5 0 → ℝ, Last f → mix 0 f ≤ C * factorRate r 0 := by
  obtain ⟨A,ha,hA⟩ := carry_bound
  obtain ⟨B,hb,hB⟩ := growth (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) data.2.1
  refine ⟨max 1 (A*B),le_max_left ..,fun r f hf => ?_⟩
  obtain ⟨c,x,e,h⟩ := hf
  let g (a : R5 r) := ∑ v ∈ fiber r c, phi r (x v) (e v a)
  have hg (a) : 0 ≤ g a := sum_nonneg fun _ _ => pos ..
  have hh : mix 0 (fun (a : R5 r) (_ : R5 0) => g a) = N 2 g := by
    apply (sq_eq_sq₀ (mix_nn ..) (nn _ hg)).mp
    rw [mix_zero,← Real.rpow_two (N ..),N_pow (by norm_num) hg]
    simp [ZMod.card]
  refine (mix_mono (g := fun a _ => g a) (fun a b => (h a b).1) (fun a b => (h a b).2)).trans ?_
  rw [hh]
  refine (N_sum (by norm_num : (1:ℝ) ≤ 2) (fiber r c)
    (fun v a => phi r (x v) (e v a)) (fun _ _ _ => pos ..)).trans ?_
  refine (sum_le_card_nsmul _ _ (B*√2.56365^r) (fun v _ => ?_)).trans ?_
  · rw [N_perm 2 (e v) (phi r (x v))]
    exact hB ..
  rw [nsmul_eq_mul,factorRate,Nat.sub_zero,mul_zero,pow_zero,mul_one,mul_pow]
  exact (mul_le_mul_of_nonneg_right (hA r c) (by positivity)).trans (by
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

structure Row (r : ℕ) where
  D : R5 r → ℝ
  M : R5 r → ℝ
  P : R5 r → ℝ
  Q : R5 r → ℝ
  A : (R5 r)ˣ
  B : (R5 r)ˣ
  C : (R5 r)ˣ
  E : (R5 r)ˣ
  L : (R5 r)ˣ
  T : (R5 r)ˣ
  z : R5 r
  J : R5 r
  hd : ∀ i, 0 ≤ D i
  hm : ∀ i, 0 ≤ M i
  test : Correlations.cube (Correlations.corr D)^2 * Correlations.cube (Correlations.corr M)^2 *
      Correlations.cube (Correlations.energy P) * Correlations.cube (Correlations.energy Q) ≤
      ((5:ℝ)^r*3.27045^(4*r))^6

def Row.entry (t : Row r) (y b : R5 r) :=
  ∑ v, Correlations.term t.D t.M t.P t.Q t.A t.B t.C t.E t.L t.T t.z t.J b y v

theorem Row.bound (t : Row r) : mix 0 t.entry ≤ 3.27045^(2*r) := by
  have he := Correlations.at_rate t.D t.M t.P t.Q t.A t.B t.C t.E t.L t.T t.z t.J t.hd t.hm t.test
  unfold mix
  simp only [av,kept,pow_zero,one_dvd,filter_true,entry]
  rw [sum_comm]
  exact he

end
end CountingV3.Projected
