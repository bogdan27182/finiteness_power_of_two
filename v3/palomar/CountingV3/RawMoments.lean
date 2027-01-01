module

public import CountingV3.Completion

@[expose] public section


/-! Isolate the ordinary and maximal slope moments and the projected
quadratic moment. Complete the interval and normalize the estimates for
the level-set proof. -/
namespace CountingV3.Completion
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def Raw {l : ℕ} (T : Finset (R5 l)) (u R : ℝ) (f : R5 l → ℝ) :=
  ∑ a ∈ T, (f a)^u ≤ 5^l * R^u

def mainScale (l k : ℕ) := exp (((l:ℝ)+k)*log 3.95541)
def errorScale (l k : ℕ) :=
  exp (((l:ℝ)-k)*log 3.27045 + k*(log 3.95541 + log 4.7163))

def Ordinary {l : ℕ} (T : Finset (R5 l)) (u M : ℝ) : Prop :=
  ∀ k ≤ l, ∀ J x, Raw (univ.filter fun θ => down l k θ ∈ T)
    u (M * mainScale l k) (base (l+k) J x)

def Quadratic {l : ℕ} (T : Finset (R5 l)) (M : ℝ) : Prop :=
  ∀ k ≤ l, k ≠ 0 → ∀ J C, ¬ 5 ∣ C → ∀ x,
    Raw T 2 (M * errorScale l k) (fun a => |avg l k (twist l k J C x) a|)

def Maximal {l : ℕ} (T : Finset (R5 l)) (b v M : ℝ) : Prop :=
  ∀ j ≤ l, ∃ f : R5 l → ℝ, (∀ a, 0 < f a) ∧ Raw T v (M * exp (j*log 4.17643)) f ∧
    (∀ a ∈ T, f a ≤ M * exp (j*log b)) ∧
    ∀ a : ℕ, ¬5 ∣ a → (a:R5 l) ∈ T → ∀ c : ℤ, ∀ x : ℝ,
      (∑ w ∈ fiber j c, liftAbs j (x+↑(a*w))) ≤ f a

def Bounds : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ l : ℕ, 1 ≤ l →
    ∃ T : Fin 5 → Finset (R5 l), (∀ a, ∃ i, a ∈ T i) ∧
      ∀ i, ∃ b u v : ℝ, listed b u v ∧
        Ordinary (T i) u (A*(l:ℝ)^d) ∧ Maximal (T i) b v (A*(l:ℝ)^d) ∧ Quadratic (T i) (A*(l:ℝ)^d)

theorem normalize {l : ℕ} {T : Finset (R5 l)} {f : R5 l → ℝ} {u R : ℝ}
    (hr : 0 < R) (hf : ∀ i, 0 ≤ f i) (h : Raw T u R f) :
    Moment T u (fun a => f a / R) := by
  refine ⟨fun i => div_nonneg (hf i) hr.le,?_⟩
  simp_rw [fun i => Real.div_rpow (hf i) hr.le u]
  rwa [← sum_div,div_le_iff₀ (rpow_pos_of_pos hr _)]

theorem unscale {l k : ℕ} (f : R5 (l+k) → ℝ) {M D : ℝ} (hm : 0 < M) (hd : 0 < D)
    (P : Finset (R5 l)) :
    ∑ a ∈ P, avg l k f a = M * (D * ∑ a ∈ P, avg l k (fun θ => f θ / (M*D)) a) := by
  simp only [avg,← sum_div]
  field_simp

theorem initial {l : ℕ} (hl : 1 ≤ l) {T : Finset (R5 l)} {u M : ℝ} (hm : 0 < M) (hu : 1 ≤ u)
    (ha : Ordinary T u M) (hq : Quadratic T M) : Initial T (100*M) u := by
  intro k hk J C hc x
  let f := base (l+k) J x
  let E := avg l k (twist l k J C x)
  let t := fun a => |E a| / (M * errorScale l k)
  have he : 0 < errorScale l k := exp_pos _
  have hb : 0 < mainScale l k := exp_pos _
  have hf (θ) : 0 ≤ f θ := sum_nonneg fun _ _ => linear_nonneg ..
  have hg := project_moment hu (normalize (by positivity) hf (ha k hk J x))
  have ht : Moment T 2 t := by
    by_cases h : k = 0
    · subst k
      simp [Moment,t,E,avg,twist_zero]
    · exact normalize (by positivity) (fun _ => abs_nonneg _) (hq k hk h J C hc x)
  refine ⟨_,t,hg,ht,fun P _ => ?_⟩
  have he' : ∑ a ∈ P, E a ≤ M * (if k = 0 then 0 else errorScale l k * ∑ a ∈ P, t a) := by
    split
    · subst k
      simp [E,avg,twist_zero]
    · rw [mul_sum,mul_sum]
      refine sum_le_sum fun a _ => (le_abs_self _).trans (le_of_eq ?_)
      unfold t
      field_simp
  refine (complete hl hc x P).trans ?_
  rw [sum_add_distrib,unscale f hm hb P]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he') (by positivity : 0 ≤ 100 / (5:ℝ)^l)).trans ?_
  rw [← mul_add,← mul_assoc,div_mul_eq_mul_div]
  exact le_rfl

theorem maximal {l : ℕ} {T : Finset (R5 l)} {b v M : ℝ} (hm : 0 < M) (hv : 0 < v)
    (h : Maximal T b v M) : ∃ H, AffineMoments T (100*M) b v H := by
  let f (j : ℕ) := if hj : j ≤ l then (h j hj).choose else fun _ => (1:ℝ)
  let R (j : ℕ) := M * exp (j*log 4.17643)
  refine ⟨fun j a => v * log (f j a / R j), fun j hj => ?_⟩
  have he : f j = (h j hj).choose := dif_pos hj
  simp only [he]
  obtain ⟨hp,hs,hu,ha⟩ := (h j hj).choose_spec
  have hr : 0 < R j := mul_pos hm (exp_pos _)
  have ht (a : R5 l) := div_pos (hp a) hr
  constructor
  · have hh (a : R5 l) : exp (v * log ((h j hj).choose a / R j)) =
        ((h j hj).choose a / R j)^v := by rw [Real.rpow_def_of_pos (ht _),mul_comm]
    simp_rw [hh]
    exact (normalize hr (fun i => (hp i).le) hs).2
  intro a ha' hat c x
  refine (ha a ha' hat c x).trans ?_
  have hM : M ≤ 100 * M := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (exp_pos _).le)
  rw [mul_div_cancel_left₀ _ hv.ne']
  rcases le_total (j*log b) (j*log 4.17643 + log ((h j hj).choose a / R j)) with h₀|h₀
  · rw [min_eq_left h₀]
    exact hu _ hat
  · rw [min_eq_right h₀,exp_add,exp_log (ht _),← mul_assoc,← show R j = _ from rfl,
      mul_div_cancel₀ _ hr.ne']

theorem slope_estimates (h : Bounds) : SlopeEstimates := by
  obtain ⟨A,hA,d,h⟩ := h
  refine ⟨100*A,by positivity,d,fun l hl => ?_⟩
  obtain ⟨T,ht,hT⟩ := h l hl
  refine ⟨T,ht,fun i => ?_⟩
  obtain ⟨b,u,v,hr,ha,hb,hq⟩ := hT i
  have hu : 1 ≤ u := le_trans (by norm_num) (listed_range hr).2.2
  have hv : 0 < v := by
    rcases hr with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
  rw [mul_assoc]
  exact ⟨b,u,v,hr,initial hl (by positivity) hu ha hq,maximal (by positivity) hv hb⟩

end
end CountingV3.Completion
