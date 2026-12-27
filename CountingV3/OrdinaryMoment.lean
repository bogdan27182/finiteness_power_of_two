module

public import CountingV3.Absorption

@[expose] public section

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Section 5, ordinary digits. The contraction is closed by strong
induction uniformly in both the integer translation and the shift. -/
variable {s i j k : ℕ} {S : PairGrid.Class} {b p D C : ℝ}

theorem liftData_of_grids (h₁ : Grid 1 1.582161) (h₂ : Grid 2 (√2.56365))
    (h₇ : Grid 3.5 1.761024) : LiftData :=
  ⟨growth (by norm_num) (by norm_num) h₁,
   growth (by norm_num) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) h₂,
   growth (by norm_num) (by norm_num) h₇⟩

def Small (k : ℕ) :=
  ∀ c x, ((fiber k c).card:ℝ) * av (phi k x) ≤ 1/2 * 3.95541^k

theorem small (h : Growth 1 1.582161) : ∃ k : ℕ, 0 < k ∧ Small k := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨A,hA,hc⟩ := carry_bound
  have he : (2.500001:ℝ)*1.582161/3.95541 < 1 :=
    (div_lt_one (by norm_num)).mpr mass_tests.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he).const_mul (A*B)
  rw [mul_zero] at ht
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  refine ⟨k,hk,fun c x => ?_⟩
  have hh : av (phi k x) ≤ B*1.582161^k := by simpa [N] using h k x
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hk'
  exact (mul_le_mul (hc k c) hh (av_nonneg (pos k x)) (by positivity)).trans
    (by rw [mul_pow] at hk'; linarith only [hk'])

theorem low_moment (ht : 8 ≤ i) (hl : k ≤ i) (h : Small k)
    (hp : 2 ≤ p) (J : ℕ) (x : ℝ) :
    N p (P k (Z S (i+k) J x)) ≤ 1/2 * 3.95541^k * N p (Z S i J x) := by
  have hp' : 0 < p := by linarith
  rw [← N_mul hp' (by positivity) (Z_nn S i J x)]
  refine conditional hp' (fun a => av_nonneg fun _ => Z_nn ..)
    (fun _ => mul_nonneg (by positivity) (Z_nn ..)) ?_
  intro a
  refine (N_mono hp' (fun u => av_nonneg fun _ => Z_nn ..)
    (fun u => P_low (S := S) ht hl h J x a u)).trans ?_
  rw [N_const hp' _ (mul_nonneg (by positivity) (Z_nn ..))]

theorem low_any (hs : 2*k+8 ≤ s) (h : Small k) (hp : 2 ≤ p) (J : ℕ) (x : ℝ)
    (hi : ∀ t < s, N p (Z S t J x) ≤ C*3.95541^t) (hk : 0 < k) :
    N p (P k (Z S s J x)) ≤ 1/2*(C*3.95541^s) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ s by omega)
  refine (low_moment (by omega : 8 ≤ l) (by omega) h hp J x).trans
    ((mul_le_mul_of_nonneg_left (hi l (by omega)) (by positivity)).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

def Rate (b p : ℝ) := contraction b 3.95541 p 3.5 1.761024 < 1

theorem high_any (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hp : 2 ≤ p) (hr : Rate b p) (hn : UniformNoise k) :
    ∃ n : ℕ, ∀ s ≥ n, ∀ C : ℝ, 1 ≤ C → ∀ J x,
      (∀ t < s, N p (Z S t J x) ≤ C*3.95541^t) →
      N p (fun a => |high k (Z S s J x) a|) ≤ 1/2*(C*3.95541^s) := by
  obtain ⟨E,hE,h⟩ := hn
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  obtain ⟨n,hN⟩ := absorb 1 hb (by norm_num : (1:ℝ) ≤ 3.95541) hd hE hp (by norm_num) hr
  refine ⟨2*(n+k+8),fun s hs C hc J x ih => ?_⟩
  let j := s/2
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le' (show j ≤ s by unfold j; omega)
  have hi₀ : 8 ≤ i := by unfold j at *; omega
  have hj : j ≤ i := by unfold j at *; omega
  have hj' : i ≤ j+1 := by unfold j at *; omega
  have hjk : k ≤ j := by unfold j; omega
  have hjn : n ≤ j := by unfold j; omega
  have hil : i < s := by unfold j at *; omega
  have hp' : 0 < p := by linarith
  have hc' := zero_lt_one.trans_le hc
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨A,hA,h₀⟩ := h j
  rw [hi,N_le hp' (fun a => abs_nonneg _) (by positivity)]
  refine (residual (S := S) hb hD hi₀ hj hjk hp hA J x).trans
    (le_trans ?_ (hN j hjn i hj hj' C hc))
  have hm := ih i hil
  have h₁ := nn p (Z_nn S i J x)
  have h₂ := nn 1.75 (noise_nn k A)
  gcongr

theorem N_decomp (hp : 2 ≤ p) (f : R5 s → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    N p f ≤ N p (P k f) + N p (fun i => |high k f i|) := by
  have he (a) : 0 ≤ P k f a := av_nonneg fun _ => hf _
  refine le_trans ?_ (N_add (by linarith : 1 ≤ p) he (fun i => abs_nonneg (high k f i)))
  exact N_mono (by linarith) hf fun i =>
    sub_le_iff_le_add'.mp (le_abs_self (f i - P k f i))

theorem ordinary_growth (data : LiftData) (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hp : 2 ≤ p) (hr : Rate b p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s J x, N p (Z S s J x) ≤ C*3.95541^s := by
  obtain ⟨k,hk,h₁⟩ := small data.1
  obtain ⟨n,hn⟩ := high_any hb hD hp hr (uniform_noise data.2.1 data.2.2 k)
  let m := n+2*k+8
  let C := D*b^m
  have hd : 1 ≤ D := le_trans (by norm_num) hD.1
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hb)
  have hp' : 0 < p := by linarith
  have hb' := zero_lt_one.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  refine ⟨C,hc,fun s J x => ?_⟩
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases h : s < m
    · refine (N_mono hp' (Z_nn S s J x) (sup_Z hb hD s J x)).trans ?_
      rw [N_const hp' _ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb h.le) hd'.le).trans
        (le_mul_of_one_le_right (zero_le_one.trans hc) (one_le_pow₀ (by norm_num)))
    have hh := hn s (by unfold m at h; omega) C hc J x ih
    have hl := low_any (by unfold m at h; omega : 2*k+8 ≤ s) h₁ hp J x ih hk
    exact (N_decomp hp _ (Z_nn S s J x) k).trans (by linarith only [hl,hh])

end
end CountingV3.Slope
