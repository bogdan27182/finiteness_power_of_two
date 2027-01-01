module

public import CountingV3.SampleLow

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law
variable (A : Alphabet) (d : ℤ)
def delta := ((10:ℤ)^A.m-1)*d

theorem words_offset (c : ℤ) :
    (offset A d).words A.m c = A.words A.m (c-delta A d) := by
  ext v
  simp only [Alphabet.words,mem_filter,offset_val A d dvd_rfl]
  rw [show A.valAt A.m v + (10^A.m-1)*d-c =
    A.valAt A.m v-(c-delta A d) by unfold delta; ring]
  rfl

theorem offset_mass (c : ℤ) :
    (offset A d).massAt A.m c = A.massAt A.m (c-delta A d) := by
  unfold Alphabet.massAt
  rw [words_offset,offset_w]

theorem offset_V (c : ℤ) (x : ℝ) (a : R5 A.m) :
    (offset A d).V A.m c x a 0 =
      A.V A.m (c-delta A d) (x+(a*delta A d).val) a 0 := by
  rw [← A.V_shift]
  unfold Alphabet.V
  rw [words_offset,offset_w]
  refine sum_congr rfl fun v _ => ?_
  rw [offset_val A d dvd_rfl,Int.cast_add,mul_add,add_zero]
  rfl

theorem offset_psi (x : ℝ) :
    (offset A d).psi A.m x = A.psi A.m x := by
  have he (y : ℝ) : (offset A d).polyW A.m y = A.polyW A.m y * e ((delta A d:ℝ)*y) := by
    unfold Alphabet.polyW Alphabet.poly
    rw [offset_w,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    rw [offset_val A d dvd_rfl,Int.cast_add,add_mul,e_add,mul_assoc]
    rfl
  funext a
  unfold Alphabet.psi Alphabet.lift
  simp_rw [he,_root_.norm_mul,norm_e,mul_one]

theorem mesh_exists {m : ℕ} {f : ℝ → ℝ} {a b : ℝ} (hb : a < b)
    (hf : ∀ x, f x ≤ a) (L : ℝ) : ∃ M, Alphabet.Mesh m M f L b := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (L/(b-a)))
  have hh : (0:ℝ) < M := (le_max_left ..).trans_lt hM
  have hg := (div_lt_iff₀ (sub_pos.mpr hb)).mp ((le_max_right ..).trans_lt hM)
  refine ⟨M,by exact_mod_cast hh,fun t _ => ?_⟩
  rw [mul_one_div]
  have : L/M < b-a := (div_lt_iff₀ hh).mpr (by rwa [mul_comm])
  linarith only [this,hf ((t:ℝ)/M)]

theorem V_residue (c : ℤ) (x : ℝ) (a : R5 A.m) :
    A.V A.m c x a 0 = A.V A.m (c:ZMod (2^A.m)).val x a 0 := by
  unfold Alphabet.V
  rw [A.words_eq A.m c]

end
end CountingV3.Projected.Sample
