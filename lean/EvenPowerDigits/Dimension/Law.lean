import EvenPowerDigits.Dimension.PadicSeries

/-!
Cylinder probabilities for arbitrary one-digit distributions. In particular
the largest mass computed in Balls.lean is the largest mass of a ball
under the law of the independent, uniform digit series.
-/

namespace EvenPowerDigits.Dim.System

noncomputable section

open Finset MeasureTheory Filter
open scoped Topology

variable (S : System) {t : ℕ}

def cylinder (w : Fin t → S.D) := {a : ℕ → S.D | S.first t a = w}

def coordinate (w : Fin t → S.D) (i : ℕ) : Set S.D :=
  if h : i < t then {w ⟨i,h⟩} else Set.univ

theorem coordinate_measurable (w : Fin t → S.D) (i : ℕ) :
    MeasurableSet (S.coordinate w i) := by
  unfold coordinate
  split
  · exact measurableSet_singleton _
  exact MeasurableSet.univ

theorem cylinder_eq (w : Fin t → S.D) :
    S.cylinder w = (range t : Set ℕ).pi (S.coordinate w) := by
  ext a
  change S.first t a = w ↔ _
  rw [Set.mem_pi]
  constructor
  · rintro rfl i hi
    rw [coordinate,dif_pos (mem_range.mp hi)]
    rfl
  · intro h
    funext i
    have hh := h i.val (mem_range.mpr i.isLt)
    rw [coordinate,dif_pos i.isLt] at hh
    exact hh

theorem cylinder_measurable (w : Fin t → S.D) : MeasurableSet (S.cylinder w) := by
  rw [S.cylinder_eq]
  exact MeasurableSet.pi (countable_toSet _) (fun i _ => S.coordinate_measurable w i)

theorem cylinder_mass (π : Measure S.D) [IsProbabilityMeasure π] (w : Fin t → S.D) :
    (Measure.infinitePi (fun _ : ℕ => π)).real (S.cylinder w) =
      ∏ i : Fin t, π.real {w i} := by
  rw [S.cylinder_eq,Measure.real_def,Measure.infinitePi_pi _
    (fun i _ => S.coordinate_measurable w i),ENNReal.toReal_prod,← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [coordinate,dif_pos i.isLt]
  rfl

theorem law_ball (π : Measure S.D) [IsProbabilityMeasure π] (t : ℕ) (x : Level S.p t) :
    (S.law π).real (ball t x) =
      ∑ w : Fin t → S.D, if (↑(value S.base w) : Level S.p t) = x
        then ∏ i : Fin t, π.real {w i} else 0 := by
  let W := univ.filter (fun w : Fin t → S.D => (↑(value S.base w) : Level S.p t) = x)
  have he : S.series ⁻¹' ball t x = ⋃ w ∈ W, S.cylinder w := by
    ext a
    change PadicInt.toZModPow t (S.series a) = x ↔ _
    rw [S.series_mod]
    simp [W,cylinder]
  have hd : (W:Set (Fin t → S.D)).PairwiseDisjoint S.cylinder := by
    intro w _ v _ h
    exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
      h ((show S.first t _ = w from h₁).symm.trans h₂)
  rw [law,Measure.real_def,Measure.map_apply S.measurable_series (ball_measurable _ _),he,
    ← Measure.real_def,measureReal_biUnion_finset hd (fun w _ => S.cylinder_measurable w),
    ← sum_filter]
  exact sum_congr rfl fun w _ => S.cylinder_mass π w

theorem value_injective (n : ℕ) :
    Function.Injective (value S.base (n := n) (D := S.D)) := by
  intro v w he
  funext i
  exact Subtype.ext (by
    rw [← (value_digits S.base_pos S.digits v).2 i, he, (value_digits S.base_pos S.digits w).2 i])

theorem sum_words {R : Type*} [AddCommMonoid R] (n : ℕ) (g : ℕ → R) :
    ∑ w ∈ S.words n, g w = ∑ w : Fin n → S.D, g (value S.base w) := by
  rw [words,← value_words S.base_pos S.digits,sum_image (S.value_injective n).injOn]

theorem μ_ball (t : ℕ) (x : Level S.p t) : S.μ.real (ball t x) = S.mass t x := by
  rw [μ,law_ball,mass,prefixMass,hits,S.sum_words,sum_div]
  apply sum_congr rfl
  intro w _
  split <;> simp [uniform_singleton]

theorem μ_moment (q : ℝ) (t : ℕ) :
    ∑ x : Level S.p t, (S.μ.real (ball t x))^q = S.moment q t := by
  simp only [μ_ball,moment]

def m (t : ℕ) := univ.sup' univ_nonempty (fun x : Level S.p t => S.μ.real (ball t x))

theorem m_eq (t : ℕ) : S.m t = S.maxMass t := by simp only [m,μ_ball,maxMass]

theorem m_multiple (n : ℕ) : S.m (S.e*n) = S.M n / (S.D.card:ℝ)^n := by
  rw [m_eq,max_multiple]

theorem M_word_count (n : ℕ) : S.M n =
    univ.sup' univ_nonempty (fun x : Level S.p (S.e*n) =>
      ((univ.filter fun w : Fin n → S.D => (↑(value S.base w) : Level S.p (S.e*n)) = x).card:ℝ)) := by
  let g := fun x : Level S.p (S.e*n) =>
      ((univ.filter fun w : Fin n → S.D => (↑(value S.base w) : Level S.p (S.e*n)) = x).card:ℝ)
  have he (x : Level S.P n) : S.F n x = g (S.depthEquiv n x) := by
    rw [F,fiber,indicator_sum,S.sum_words]
    unfold g
    rw [indicator_sum]
    apply sum_congr rfl
    intro w _
    rw [← map_natCast (S.depthEquiv n)]
    simp only [(S.depthEquiv n).injective.eq_iff]
  apply le_antisymm
  · obtain ⟨x,h⟩ := S.attained n
    rw [h,he]
    exact le_sup' g (mem_univ _)
  apply sup'_le
  intro x _
  obtain ⟨y,rfl⟩ := (S.depthEquiv n).surjective x
  exact (he y).symm.le.trans (S.F_le n y)

end
end EvenPowerDigits.Dim.System
