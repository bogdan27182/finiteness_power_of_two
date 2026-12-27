module

public import CountingV3.Augment

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law
variable (A : Alphabet) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i)

theorem model {i : ℕ} (h : ∀ x ξ, ‖dft (values N (err A i) x) ξ‖ ≤ u ξ) :
    (ofAlphabet (full A u hu) A.m).Model i N := by
  intro x
  let b (v : ℕ) := if v < A.count A.m then A.C A.m v * e (-(A.valAt A.m v:ℝ)*x)
    else dft (values N (err A i) (N*x)) (↑(v-A.count A.m):ZMod N)
  refine ⟨b,fun (v : ℕ) hv => ?_,fun v => ?_⟩
  · change ‖b v‖ ≤ (full A u hu).W A.m v
    unfold b
    split
    · rename_i h₀
      rw [(old A u hu v h₀).2,_root_.norm_mul,norm_e,mul_one]
      exact A.norm_C ..
    rename_i h₀
    have hh := mem_range.mp hv
    rw [count] at hh
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h₀)
    rw [Nat.add_sub_cancel_left,(fresh A u hu w (by omega)).2]
    exact h ..
  rw [synthesis A i x v]
  change _ = ∑ a ∈ range ((full A u hu).count A.m),
    b a * e (-((full A u hu).valAt A.m a:ℝ)*v/N)
  unfold b
  rw [sum_all]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    have he := mem_range.mp ha
    rw [(old A u hu a he).1,if_pos he]
  refine sum_congr rfl fun z _ => ?_
  rw [(fresh A u hu z.val z.val_lt).1,if_neg (by omega),Nat.add_sub_cancel_left,
    ZMod.natCast_zmod_val,Int.cast_natCast]

theorem norm_full :
    (ofAlphabet (full A u hu) A.m).norm = (ofAlphabet A A.m).norm + ∑ z, u z :=
  sum_full A u hu (fun _ x => x)

theorem total_full (i : ℕ) (c : ℤ) (z : R5 i) :
    (ofAlphabet (full A u hu) A.m).total i c z ≤
      (ofAlphabet A A.m).total i c z + ∑ ξ, u ξ := by
  unfold Law.total Law.selected
  simp only [sum_filter]
  refine (sum_full A u hu (fun v x => if target i (v-c) z then x else 0)).le.trans ?_
  exact add_le_add le_rfl (sum_le_sum fun ξ _ => by split; exact le_rfl; exact hu _)

theorem generated {N T K i : ℕ} [NeZero N] {ε : ℝ} (h : Approx A i T ε)
    (hk : 0 < K) (hn : N = K*T^2) :
    ∃ (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i), (∑ z, u z) ≤ ε ∧
      (ofAlphabet (full A u hu) A.m).Model i N := by
  obtain ⟨u,hu,hu',hv⟩ := error_bound A i h hk hn
  exact ⟨u,hu,hu',model A u hu hv⟩

end
end CountingV3.Projected.Sample
