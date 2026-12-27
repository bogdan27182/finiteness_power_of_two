module

public import CountingV3.SampleShift

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted
variable (A : Alphabet) (i : ℕ)

def err (x : ℝ) : ℂ := ↑‖digitProduct i x‖ - A.polyC A.m (-x)
def lip := Slope.cost i + A.costW A.m (A.C A.m)

theorem lip_nn : 0 ≤ lip A i := add_nonneg (cost_nonneg i) (A.cost_nn ..)

theorem err_per : Function.Periodic (err A i) 1 := by
  intro x
  have he := product_period i x 1
  have hh := A.per A.m (A.C A.m) (-x) (-1)
  simp only [Int.cast_one,Int.cast_neg] at he hh
  rw [err,err,he,neg_add,Alphabet.polyC,hh]

theorem err_lip (x y : ℝ) : ‖err A i x-err A i y‖ ≤ lip A i * |x-y| := by
  rw [err,err,sub_sub_sub_comm,lip,add_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le ..).trans (product_lip ..)
  simpa only [Alphabet.polyC,neg_sub_neg,abs_sub_comm y x] using A.lip A.m (A.C A.m) (-x) (-y)

/-- The integer T controls the width of the averaging window.
The mesh bounds the uniform error of the finite polynomial. -/
def Approx (T : ℕ) (ε : ℝ) :=
  0 < T ∧ ∃ (E : ℝ) (M : ℕ), 0 ≤ E ∧
    Alphabet.Mesh 0 M (fun x => ‖err A i x‖) (lip A i) E ∧
    T*E + lip A i/T + lip A i/T ≤ ε

theorem error_bound {N T K : ℕ} [NeZero N] {ε : ℝ} (h : Approx A i T ε)
    (hk : 0 < K) (hn : N = K*T^2) :
    Controls N (err A i) ε := by
  obtain ⟨ht,E,M,he,hm,hε⟩ := h
  have hh (x : ℝ) : ‖err A i x‖ ≤ E := by
    refine Alphabet.mesh hm ?_ (lip_nn A i) ?_ x
    · intro w
      simp only [pow_zero,err_per A i w]
    intro u v
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
      ((abs_norm_sub_norm_le ..).trans (err_lip A i u v)))
  obtain ⟨u,hu,hu',hv⟩ := control hk ht hn (lip_nn A i) he (err_per A i) hh (err_lip A i)
  exact ⟨u,hu,hu'.trans hε,hv⟩

theorem synthesis {N : ℕ} [NeZero N] (x : ℝ) (v : ℕ) :
    (↑‖digitProduct i (x+v/N)‖:ℂ) =
    (∑ a ∈ range (A.count A.m), A.C A.m a * e (-(A.valAt A.m a:ℝ)*x) *
      e (-(A.valAt A.m a:ℝ)*v/N)) +
    ∑ ξ : ZMod N, dft (values N (err A i) (N*x)) ξ * e (-(ξ.val:ℝ)*v/N) := by
  have he := inverse (values N (err A i) (N*x)) v
  have := npos (N := N)
  have hh (ξ : ZMod N) : ch (-((v:ZMod N)*ξ)) = e (-(ξ.val:ℝ)*v/N) := by
    rw [show -((v:ZMod N)*ξ) = ↑(-(ξ.val:ℤ)*v) by push_cast; simp [mul_comm],ch_int]
    push_cast
    rfl
  simp_rw [hh] at he
  rw [← Int.cast_natCast (R := ZMod N) v,vals (err_per A i),Int.cast_natCast,
    show (N*x+v)/N = x+v/N by field_simp] at he
  rw [he,err,← sub_eq_iff_eq_add',sub_right_inj]
  unfold Alphabet.polyC Alphabet.poly
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc,← e_add]
  congr 2
  ring

end
end CountingV3.Projected.Sample
