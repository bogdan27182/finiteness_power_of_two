import EvenPowerDigits.Dimension.Law

/-! Residue balls generate the Borel sets and determine a finite measure. -/

namespace EvenPowerDigits.Dim

open MeasureTheory TopologicalSpace

variable {p t u : ℕ} [Fact p.Prime]

def balls (p : ℕ) [Fact p.Prime] : Set (Set ℤ_[p]) :=
  {s | ∃ t, ∃ x : Level p t, s = ball t x}

theorem reduce_padic (h : t ≤ u) (z : ℤ_[p]) :
    proj t (PadicInt.toZModPow u z) = PadicInt.toZModPow t z := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  rw [← PadicInt.cast_toZModPow t u h,ZMod.cast_eq_val]
  rfl

theorem ball_subset {x : Level p t} {y : Level p u} (h : t ≤ u) :
    ball u y ⊆ ball t x ↔ proj t y = x := by
  constructor
  · intro hs
    have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
    have he : PadicInt.toZModPow u (y.val : ℤ_[p]) = y := by
      rw [map_natCast,ZMod.natCast_zmod_val]
    exact (congrArg (proj t) he).symm.trans ((reduce_padic h _).trans (hs he))
  intro he z hz
  change PadicInt.toZModPow u z = y at hz
  change PadicInt.toZModPow t z = x
  rw [← reduce_padic h,hz,he]

theorem balls_pi (p : ℕ) [Fact p.Prime] : IsPiSystem (balls p) := by
  rintro _ ⟨t,x,rfl⟩ _ ⟨u,y,rfl⟩ ⟨z,hx,hy⟩
  change PadicInt.toZModPow t z = x at hx
  change PadicInt.toZModPow u z = y at hy
  subst x y
  rcases le_total t u with h|h
  · rw [Set.inter_eq_right.mpr ((ball_subset h).mpr (reduce_padic h z))]
    exact ⟨_,_,rfl⟩
  rw [Set.inter_eq_left.mpr ((ball_subset h).mpr (reduce_padic h z))]
  exact ⟨_,_,rfl⟩

theorem balls_basis (p : ℕ) [Fact p.Prime] : IsTopologicalBasis (balls p) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hp' : (0:ℝ) < p := by linarith
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨t,x,rfl⟩
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change PadicInt.toZModPow t z = x at hz
    rw [← hz,ball_center]
    exact Metric.closedBall_mem_nhds _ (by positivity)
  intro z U hz hU
  obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  refine ⟨ball n (PadicInt.toZModPow n z),⟨_,_,rfl⟩,rfl,?_⟩
  rw [ball_center]
  exact (Metric.closedBall_subset_ball hn).trans hu

theorem ball_univ (p : ℕ) [Fact p.Prime] : ball 0 (0:Level p 0) = Set.univ := by
  ext z
  simp only [ball,Set.mem_ofPred,Set.mem_univ,iff_true]
  rw [← reduce_padic (le_refl 0),proj_zero]

theorem measure_ext_balls {μ ν : Measure ℤ_[p]} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t, ∀ x : Level p t, μ.real (ball t x) = ν.real (ball t x)) :
    μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (balls p) (fun _ => Set.univ)
    (balls_basis p).borel_eq_generateFrom (balls_pi p) (Set.iUnion_const _)
    (fun _ => ⟨0,0,(ball_univ p).symm⟩) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨t,x,rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h t x)

end EvenPowerDigits.Dim
