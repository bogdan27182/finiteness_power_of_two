module

public import CountingV3.FrequencyLaw

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape
variable (P Q : Law) {i h : ℕ}

theorem first_rep (z : R5 (i+h)) : target i (rep z) (lo i z) := by
  refine ⟨dvd_trans (pow_dvd_pow _ (by omega)) (rep_ok z).1,?_⟩
  rw [lo_cut (by omega : i ≤ i+h),← map_intCast (cut (by omega : i ≤ i+h)) (rep z),(rep_ok z).2]

def carry (i : ℕ) (u : ℤ) := - (u / 10^i)

theorem peel_target (u v : ℤ) (z : R5 (i+h)) (q : R5 h) :
    target (i+h) (u+10^i*v) (z+10^i*q.val) ↔
      target i u (lo i z) ∧ target h (v-carry i (u-rep z)) q := by
  rw [target_shift,target_add u _ _ (first_rep z),target_rep,pow_add]
  by_cases hu : (10:ℤ)^i ∣ u-rep z
  · have he : u+10^i*v-(rep z+10^i*rep q) =
        10^i*(v-carry i (u-rep z)-rep q) := by
      unfold carry
      linear_combination -(Int.mul_ediv_cancel' hu)
    rw [he,mul_dvd_mul_iff_left (by positivity),and_iff_right hu]
  rw [iff_false_intro hu,false_and,iff_false]
  intro hd
  apply hu
  have hh := dvd_of_mul_right_dvd hd
  simpa only [show u+10^i*v-(rep z+10^i*rep q)-(10^i*(v-rep q)) = u-rep z by ring] using
    dvd_sub hh (dvd_mul_right ((10:ℤ)^i) (v-rep q))

theorem total_times (c : ℤ) (z : R5 (i+h)) (q : R5 h) :
    (P.times Q i).total (i+h) c (z+10^i*q.val) =
      ∑ v ∈ P.selected i c (lo i z), P.mass v *
        Q.total h (carry i (P.val v-c-rep z)) q := by
  rw [total,selected,sum_filter]
  change (∑ p ∈ P.t ×ˢ Q.t, if target (i+h) (P.val p.1 + 10^i*Q.val p.2 - c) (z+10^i*q.val) then P.mass p.1*Q.mass p.2 else 0) = _
  rw [sum_product,selected,sum_filter]
  simp only [total,selected,sum_filter,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [show ∀ w, P.val v+10^i*Q.val w-c = P.val v-c+10^i*Q.val w from fun w => by ring,
    peel_target]
  by_cases hv : target i (P.val v-c) (lo i z) <;> simp [hv,mul_ite]

theorem layer (c : ℤ) {K : (R5 h → ℝ) → Prop} (hq : ∀ a, K (Q.total h a)) :
    Layer ((P.times Q i).total (i+h) c) (P.total i c) K := by
  intro z
  let s := P.selected i c (lo i z)
  let e := (Fintype.equivFin ↥s).symm
  have hs (f : P.α → ℝ) : ∑ j, f (e j) = ∑ v ∈ s, f v :=
    (e.sum_comp (fun j => f j.val)).trans (s.sum_attach f)
  let d (v : P.α) := carry i (P.val v-c-rep z)
  refine ⟨_,fun j => P.mass (e j),fun j => Q.total h (d (e j)),fun _ => P.nn _,
    (hs _).le,fun q => ?_,fun _ _ => Q.total_nn ..,fun _ => hq _⟩
  rw [total_times]
  exact (hs (fun v => P.mass v * Q.total h (d v) q)).symm.le

end
end CountingV3.Projected.Law
