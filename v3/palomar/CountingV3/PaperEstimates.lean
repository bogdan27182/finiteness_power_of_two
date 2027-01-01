module

public import CountingV3.SeriesRows

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

/-- Growth estimates for grouped five-place series, with strict rates before rounding. -/
def FiveEstimate :=
  ∃ B H d T : ℝ, 0 ≤ H ∧ H < 2.9809 ∧ 0 ≤ d ∧ d < 1.826952 ∧
    0 ≤ T ∧ T < Alphabet.fiveRate ∧ ∀ m : ℕ, 8 ≤ m → 5 ∣ m →
    ∃ F : Series, F.Fits m ∧ (∀ c, F.mass m c ≤ B*H^m) ∧
      (∀ x, Slope.N 3 (F.psi m x) ≤ B*d^m) ∧
      (∀ a : R5 m, ¬ 5 ∣ a.val → ∀ c x, F.value m c x a ≤ B*T^m)
/-- Majorants and growth estimates for grouped six-place weights on one slope class. -/
def SixEstimate (S : PairGrid.Class) (t : ℝ) :=
  ∃ B H d T : ℝ, 0 ≤ H ∧ H < 2.639205 ∧ 0 ≤ d ∧ d < 1.808928 ∧
    0 ≤ T ∧ T < t ∧ ∀ m : ℕ, 8 ≤ m → 6 ∣ m →
    ∃ A : Alphabet, A.m = m ∧ A.Positive ∧ A.Major ∧
      (∀ v ∈ A.deleted, A.valAt A.m v = 0) ∧
      (∑ v ∈ A.deleted, A.W A.m v) ≤ 1.670547^A.m ∧
      (∀ c, A.massAt A.m c ≤ B*H^A.m) ∧
      (∀ x, Slope.N 3.5 (A.psi A.m x) ≤ B*d^A.m) ∧
      (∀ a : R5 A.m, good S a → ∀ c x, A.V A.m c x a 0 ≤ B*T^A.m)
/-- Full analytic assumptions for the individual bound. None is needed for most steps. -/
def PaperEstimates :=
  LiftData ∧ SupGrowth ∧ (∃ F : Series, F.Digit) ∧ FiveEstimate ∧ CorrelationEstimate ∧
  ∃ G : PairGrid.Classes, ∀ i, SixEstimate (G.S i) (rowBound (G.b i))

/-- Any fixed multiplicative loss is absorbed in all sufficiently long blocks. -/
theorem absorb_loss {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*a^n < b^n := by
  have hb := ha.trans_lt hab
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rwa [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at hn

theorem choose_multiple {p : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (h : ∀ᶠ m : ℕ in atTop, p m) : ∃ m : ℕ, 8 ≤ m ∧ d ∣ m ∧ p m := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  have hh : n+8 ≤ d*(n+8) := Nat.le_mul_of_pos_left _ hd
  exact ⟨d*(n+8),by omega,dvd_mul_right ..,hn _ (by omega)⟩

theorem choose_five (h : FiveEstimate) : ∃ m : ℕ, 8 ≤ m ∧ ∃ F : Series, F.Five m := by
  obtain ⟨B,H,d,T,hH,hH',hd,hd',ht,ht',h⟩ := h
  obtain ⟨m,hm,h₅,h₁,h₂,h₃⟩ := choose_multiple (by decide : 0 < 5)
    ((absorb_loss hH hH' B).and ((absorb_loss hd hd' B).and (absorb_loss ht ht' B)))
  obtain ⟨F,hF,h⟩ := h m hm h₅
  exact ⟨m,hm,F,hF,_,_,_,h₁,h₂,h₃,h⟩

theorem choose_six {S : PairGrid.Class} {t : ℝ} (hz : SupGrowth)
    (h : SixEstimate S t) : ∃ A : Alphabet, A.Positive ∧ A.Scalars S t := by
  obtain ⟨Z,hZ,hz⟩ := hz
  obtain ⟨B,H,d,T,hH,hH',hd,hd',ht,ht',h⟩ := h
  obtain ⟨m,hm,h₆,h₁,h₂,h₃,h₄⟩ := choose_multiple (by decide : 0 < 6)
    ((absorb_loss hH hH' B).and ((absorb_loss hd hd' B).and ((absorb_loss ht ht' B).and
      (absorb_loss (by norm_num) mass_tests.2.2.1 (4*Z)))))
  obtain ⟨A,rfl,hp,ha,h₀,hw,hmass,hpsi,hV⟩ := h m hm h₆
  have hZ' := zero_lt_one.trans_le hZ
  refine ⟨A,hp,ha,⟨by norm_num,by norm_num,fun _ => (hmass _).trans h₁.le,
    mesh_exists h₂ hpsi _,fun a h c => mesh_exists h₃ (hV a h c.val) _⟩,h₀,?_⟩
  have he : Z * 2.500032^A.m < 2*Z * 2.500032^A.m := by gcongr; linarith
  obtain ⟨M,hM⟩ := mesh_exists he (hz A.m) (Slope.cost A.m / 10^A.m)
  refine ⟨M,_,by positivity,hM,(mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_⟩
  rw [mul_pow] at h₄
  linarith only [h₄]

theorem profiles_from_estimates (h : PaperEstimates) :
    ∃ G : PairGrid.Classes, LiftData ∧ Weighted.Data G ∧ ∃ D : ℝ, 1 ≤ D ∧ Profiles D := by
  obtain ⟨hl,hz,hd,h₅,hc,G,h₆⟩ := h
  obtain ⟨M,D,hm,hD,ht⟩ := series_tables hd (choose_five h₅) hc
  exact ⟨G,hl,fun i => choose_six hz (h₆ i),
    profiles_of_expansion hm hl hz hD (assembly hD (bands_of_tables hD ht))⟩

end
end CountingV3.Projected
