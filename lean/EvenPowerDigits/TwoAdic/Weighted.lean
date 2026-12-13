import EvenPowerDigits.TwoAdic.Results
import EvenPowerDigits.Explicit.Weighted

namespace EvenPowerDigits.TwoAdic

noncomputable section

open Finset
open scoped Pointwise Classical

/-- Section 6, counting all ten digits and charging z for the upper five. -/
def weighted (z : ℝ) (g : ℤ_[2] → ℝ) (u : ℤ_[2]) :=
  ∑ a ∈ range 10, if (2:ℤ_[2]) ∣ u-a then
    (if a < 5 then 1 else z) * g (quotient u a) else 0

variable {t : ℕ} {a : ℤ → ℝ} {g : ℤ_[2] → ℝ} {z : ℝ} {v : Array ℕ}

theorem Represents.apply_weighted (h : Represents t g a) (z : ℝ) :
    Represents (t+1) (weighted z g) (Explicit.T z t a) := by
  intro u x hx
  unfold weighted Explicit.T
  apply sum_congr rfl
  intro d _
  by_cases hd : (2:ℤ) ∣ x - d
  · rw [if_pos ((parity hx _).mpr hd),if_pos hd,h _ _ (quotient_rep hx _ hd)]
  rw [if_neg (mt (parity hx _).mp hd),if_neg hd]

theorem weighted_mass (z : ℝ) (j : ℕ) :
    Represents j ((weighted z)^[j] (fun _ => 1)) (Explicit.mass z j) := by
  induction j with
  | zero =>
    intro u x _
    exact (Explicit.mass_zero _ _).symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',show Explicit.mass z (j+1) =
      Explicit.T z j (Explicit.mass z j) from funext (Explicit.mass_succ _ le_rfl)]
    exact ih.apply_weighted z

theorem weighted_zero (z : ℝ) (j : ℕ) :
    ((weighted z)^[j] (fun _ => 1)) 0 =
      ∑ w ∈ range (10^j), if 2^j ∣ w then z^(largePositions w).ncard else 0 := by
  rw [weighted_mass z j 0 0 (by simp)]
  simp only [Explicit.mass,sub_zero]
  apply sum_congr rfl
  intro w _
  have he : (2:ℤ)^j ∣ (w:ℤ) ↔ 2^j ∣ w := by norm_cast
  simp only [he]

def lift (t : ℕ) (v : Array ℕ) (u : ℤ_[2]) :=
  (Explicit.entry v (PadicInt.toZModPow t u).val : ℝ)

theorem lift_represents (t : ℕ) (v : Array ℕ) : Represents t (lift t v) (Explicit.weight t v) := by
  intro u x hx
  have he : (PadicInt.toZModPow t u).val = Explicit.res t x := by
    apply Nat.cast_injective (R := ℤ)
    rw [hx,ZMod.val_intCast,Explicit.cast_res]
    simp
  rw [lift,he]
  rfl

theorem estimates (h : Explicit.checkVector v = true) (u : ℤ_[2]) :
    212729121707205 ≤ lift 30 v u ∧ lift 30 v u ≤ 364807976076022 ∧
    T (lift 30 v) u ≤ Explicit.L * lift 30 v u := by
  have hx := rep_eq 31 u
  have hl := lift_represents 30 v
  rw [hl.apply_T _ _ hx,hl.weaken (Nat.le_succ 30) _ _ hx]
  exact Explicit.certified h _ le_rfl _

theorem weighted_estimates (h : Explicit.checkVector v = true) (hz : 0 ≤ z)
    (u : ℤ_[2]) :
    weighted z (lift 30 v) u ≤ T (lift 30 v) u + 3*z*364807976076022 ∧
    T (lift 30 v) u + 3*z*364807976076022 ≤ (Explicit.L+3*Explicit.C*z) * lift 30 v u := by
  constructor
  · have hx := rep_eq 31 u
    have hl := lift_represents 30 v
    rw [hl.apply_T _ _ hx,hl.apply_weighted z _ _ hx]
    exact Explicit.T_le hz (by norm_num : (0:ℝ) ≤ 364807976076022) (fun i => (Explicit.certified h 30 le_rfl i).2.1) _ _
  rw [add_mul]
  have hv := estimates h u
  refine add_le_add hv.2.2 ?_
  have h' := mul_le_mul_of_nonneg_left hv.1 hz
  unfold Explicit.C
  linarith only [h']

theorem vector_extrema (h : Explicit.checkVector v = true) :
    IsLeast (Set.range (lift 30 v)) 212729121707205 ∧
    IsGreatest (Set.range (lift 30 v)) 364807976076022 ∧
    IsGreatest (Set.range fun u => T (lift 30 v) u / lift 30 v u) Explicit.L := by
  obtain ⟨hl,hu,x,he⟩ := Explicit.extrema h
  have hr := lift_represents 30 v
  have hp (u) : 0 < lift 30 v u :=
    lt_of_lt_of_le (by norm_num) (estimates h u).1
  refine ⟨⟨by rw [hr.range_eq]; exact hl,?_⟩,⟨by rw [hr.range_eq]; exact hu,?_⟩,⟨x,?_⟩,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (estimates h u).1
  · rintro _ ⟨u,rfl⟩
    exact (estimates h u).2.1
  · rw [div_eq_iff (hp _).ne',hr.apply_T _ x (map_intCast _ _),hr _ x (map_intCast _ _)]
    exact he _ le_rfl
  rintro _ ⟨u,rfl⟩
  exact (div_le_iff₀ (hp _)).mpr (estimates h u).2.2

theorem M_vector (h : Explicit.checkVector v = true) (j : ℕ) :
    Dim.five.M j ≤ Explicit.C * Explicit.L^j := by
  obtain ⟨u,hu⟩ := (M_eq j).1
  rw [← hu]
  exact compare Explicit.L Explicit.L_pos.le 212729121707205 364807976076022
    (by norm_num) (fun x => ⟨(estimates h x).1,(estimates h x).2.1⟩)
    (fun x => (estimates h x).2.2) j u

theorem weighted_iterate (h : Explicit.checkVector v = true) (hz : 0 ≤ z)
    (j : ℕ) (u : ℤ_[2]) :
    ((weighted z)^[j] (fun _ => 1)) u ≤
      Explicit.C * (Explicit.L+3*Explicit.C*z)^j := by
  rw [weighted_mass z j _ _ (rep_eq j u)]
  have hL := Explicit.L_pos
  have hC := Explicit.C_pos
  exact (Explicit.mass_upper h hz j _).trans
    (mul_le_mul_of_nonneg_right (Explicit.V_bounds h _).2 (by positivity))

end
end EvenPowerDigits.TwoAdic
