module

public import CountingV3.ShapeEval

@[expose] public section

namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i M : ℕ}

theorem fib_eq (s : ℕ) (c : ℤ) :
    fiber s c = fiber s (c:ZMod (2^s)).val := by
  let z := (c:ZMod (2^s)).val
  have hd : (2:ℤ)^s ∣ (z:ℤ)-c := by
    have hh := (ZMod.intCast_eq_intCast_iff c (z:ℤ) (2^s)).mp
      (by rw [Int.cast_natCast,show z = _ from rfl,ZMod.natCast_zmod_val])
    simpa using hh.dvd
  ext v
  simp only [fiber,mem_filter]
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨hv,by simpa [z] using dvd_sub h hd⟩
  · rintro ⟨hv,h⟩
    exact ⟨hv,by simpa [z] using dvd_add h hd⟩

theorem sum_counts (i : ℕ) (c : ℤ) (f : R5 i → ℝ) :
    ∑ v ∈ fiber i c, f v = ∑ z, counts i c z * f z := by
  rw [← sum_fiberwise_of_maps_to
    (s := fiber i c) (t := univ) (g := fun v : ℕ => (v:R5 i)) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [counts,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

def sample (i M t : ℕ) (z : R5 i) :=
  phi i (t/M) z + Slope.cost i * (1/M) / 10^i

theorem sample_bound (hM : 0 < M) (x : ℝ) :
    ∃ t ≤ M*5^i, ∀ z, phi i x z ≤ sample i M t z := by
  let y := 5^i*Int.fract (x/5^i)
  have he : x-⌊x/5^i⌋ * 5^i = y := by unfold y Int.fract; field_simp

  have hy : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hy' : y ≤ 5^i := mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  let t := ⌊M*y⌋₊
  have hi : t ≤ M*5^i := Nat.floor_le_of_le (by push_cast; gcongr)

  have he' : |y-(t:ℝ)/M| ≤ 1/M := by
    have hh : (t:ℝ)/M ≤ y := (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact Nat.floor_le (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,← add_div,
      le_div_iff₀ (by positivity),mul_comm,add_comm]
    exact (Nat.lt_floor_add_one _).le

  refine ⟨t,hi,fun z => ?_⟩
  have hp : Function.Periodic (fun w => phi i w z) (5^i) := by
    intro w
    simp only [Slope.phi]
    rw [add_right_comm]
    simpa using CountingV3.lift_add i (w+z.val) 1
  unfold sample
  rw [← hp.sub_zsmul_eq ⌊x/5^i⌋,zsmul_eq_mul,he]
  refine sub_le_iff_le_add'.mp ?_
  unfold Slope.phi
  refine (le_abs_self _).trans ((Slope.lift_lip i _ _).trans ?_)
  rw [add_sub_add_right_eq_sub]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he' (cost_nonneg _)) (by positivity)

open Correlations in
def GridTest (B : R5 i → ℝ) :=
  ∃ M : ℕ, 0 < M ∧ ∀ c : ZMod (2^i), ∀ t ≤ M*5^i, ∀ u ≤ M*5^i,
    cube (corr (counts i c.val))^2 * cube (corr B)^2 *
      cube (energy (sample i M t)) * cube (energy (sample i M u)) ≤
        ((5:ℝ)^i*3.27045^(4*i))^6

open Correlations in
def Test (B : R5 i → ℝ) :=
  ∀ c : ℤ, ∀ x y : ℝ, ∃ P Q : R5 i → ℝ, (∀ a, phi i x a ≤ P a) ∧
    (∀ a, phi i y a ≤ Q a) ∧
    cube (corr (counts i c))^2 * cube (corr B)^2 * cube (energy P) * cube (energy Q) ≤
      ((5:ℝ)^i*3.27045^(4*i))^6

theorem of_grid {B : R5 i → ℝ} (h : GridTest B) : Test B := by
  obtain ⟨N,hN,he⟩ := h
  intro c x y
  obtain ⟨t,ht',ht⟩ := sample_bound (i := i) hN x
  obtain ⟨u,hu',hu⟩ := sample_bound (i := i) hN y
  refine ⟨_,_,ht,hu,?_⟩
  have hd : counts i c = counts i (c:ZMod (2^i)).val := by
    unfold counts
    rw [fib_eq i c]
  rw [hd]
  exact he _ _ ht' _ hu'

end
end CountingV3.Projected.Shape
