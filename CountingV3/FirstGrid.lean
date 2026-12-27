module

public import CountingV3.Knots

@[expose] public section


/-! A finite endpoint check for the first arc. Each row uses the knot
values, the angular allowance and the spatial chord error. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1500000

def rowTerm (w : ℕ → ℂ) (τ : ℝ) (F : ℝ → ℝ) (x : ℝ) (j : ℕ) :=
  (‖symbol w (child j x)‖ + τ) * F (child j x)

def margin (w : ℕ → ℂ) (F : ℝ → ℝ) (a b : ℝ) (j : ℕ) :=
  slack w (child j a) (child j b) (F (child j a)) (F (child j b))

def Endpoint (w : ℕ → ℂ) (τ β : ℝ) (D : ℕ) (f : ℕ → ℝ) : Prop :=
  let F := spline D f
  ∀ i < D, ∀ x ∈ ({knot D i,knot D (i+1)} : Finset ℝ),
    (∑ j ∈ range 10, (rowTerm w τ F x j + margin w F (knot D i) (knot D (i+1)) j))
      ≤ 10*β*F x

theorem mix_sum {f g h : ℕ → ℝ} {a b t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∑ j ∈ range 10, f j ≤ a) (hg : ∑ j ∈ range 10, g j ≤ b)
    (hh : ∀ j ∈ range 10, h j ≤ mix t (f j) (g j)) :
    ∑ j ∈ range 10, h j ≤ mix t a b := by
  refine (sum_le_sum hh).trans ?_
  simp only [mix,sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hg ht.1)

theorem endpoint_bound {w : ℕ → ℂ} {τ β : ℝ} {D : ℕ} (hD : 0 < D) {f : ℕ → ℝ}
    (hf : ∀ i ≤ D, (1:ℝ)/20 ≤ f i ∧ f i ≤ 5) (he : Endpoint w τ β D f)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∑ j ∈ range 10, rowTerm w τ (spline D f) x j) ≤ 10*β*spline D f x := by
  obtain ⟨i,t,hi,ht,rfl⟩ := locate hD x hx
  let a := knot D i
  let b := knot D (i+1)
  let F := spline D f
  have ha := he i hi a (by simp [a])
  have hb := he i hi b (by simp [b])
  rw [spline_mix hD f i ht,show 10*β*mix t (F a) (F b) =
    mix t (10*β*F a) (10*β*F b) by unfold mix; ring]
  refine mix_sum ht ha hb ?_
  intro j hj
  have hpos (n : ℕ) (hn : n ≤ D) : 0 ≤ F (child j (knot D n)) := by
    have hu : knot D n ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by unfold knot; positivity, (div_le_iff₀ (by positivity)).mpr (by simpa using hn)⟩
    exact le_trans (by norm_num) (spline_bounds hD hf (child_in hj hu)).1
  have h := symbol_product w (child j a) (child j b) (hpos i hi.le) (hpos (i+1) hi) ht
  change rowTerm w τ F (mix t a b) j ≤
    mix t (rowTerm w τ F a j + margin w F a b j) (rowTerm w τ F b j + margin w F a b j)
  unfold rowTerm margin
  rw [show F (child j (mix t a b)) = mix t (F (child j a)) (F (child j b)) from
    spline_child hD f i j ht,child_mix]
  unfold mix at h ⊢
  linarith only [h]

def extendKnots (D : ℕ) (f : Fin (D+1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i ≤ D then f ⟨i,Nat.lt_succ_of_le hi⟩ else 0

def FirstGrid (a b τ β : ℝ) : Prop :=
  (∑ d ∈ range 10, angularCost d) * (5*(b-a)^2) ≤ τ ∧
  ∃ (D : ℕ) (v : Fin (D+1) → ℝ), let f := extendKnots D v
    D = 1600 ∧ (∀ i ≤ D, (1:ℝ)/20 ≤ f i ∧ f i ≤ 5) ∧
    Endpoint (g a) τ β D f ∧ Endpoint (g b) τ β D f

theorem first_grid {a b τ β t : ℝ} (h : FirstGrid a b τ β) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ F, FirstTest (g (mix t a b)) β F := by
  obtain ⟨he,D,v,hD₀,hf,ha,hb⟩ := h
  let f := extendKnots D v
  have hD : 0 < D := by omega
  refine ⟨spline D f,fun x hx =>
    ⟨(spline_bounds hD hf hx).1,(spline_bounds hD hf hx).2,?_⟩⟩
  let F := spline D f
  have h₀ : 10*β*F x = mix t (10*β*F x) (10*β*F x) := by unfold mix; ring
  rw [h₀]
  refine mix_sum ht (endpoint_bound hD hf ha x hx) (endpoint_bound hD hf hb x hx) ?_
  intro j hj
  have hp : 0 ≤ F (child j x) :=
    le_trans (by norm_num) (spline_bounds hD hf (child_in hj hx)).1
  refine (mul_le_mul_of_nonneg_right (angular_chord g_curve a b ht he (child j x)) hp).trans ?_
  exact le_of_eq (by unfold rowTerm mix; ring)

end
end CountingV3.Disc
