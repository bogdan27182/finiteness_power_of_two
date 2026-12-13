import EvenPowerDigits.Spectrum.Integral
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace EvenPowerDigits.Spectrum

open Finset
open scoped Classical

variable {h : ℕ}

def Starts (s : Code h) (i : Fin h) : Prop :=
  s i ≠ none ∧ ∀ j < i, s j = none

noncomputable def group (i : Fin h) :=
  (univ.filter fun s : Code h => Starts s i).image key

theorem starts_zero (s : Code (h+1)) : Starts s 0 ↔ s 0 ≠ none := by simp [Starts]

theorem starts_succ (s : Code (h+1)) (i : Fin h) :
    Starts s i.succ ↔ s 0 = none ∧ Starts (Fin.tail s) i := by
  simp only [Starts,Fin.forall_fin_succ,show 0 < i.succ from Nat.zero_lt_succ i.val,true_implies,Fin.succ_lt_succ_iff,Fin.tail]
  tauto

theorem starts_unique {s : Code h} {i j : Fin h} (hi : Starts s i) (hj : Starts s j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.1 (hj.2 i h)).elim
  · exact h
  · exact (hj.1 (hi.2 j h)).elim

theorem starts_iff (s : Code h) : (∃ i : Fin h, Starts s i) ↔ key s ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ hc
    exact hi.1 (congrFun (key_injective h (hc.trans (zero_key h).symm)) i)
  intro hk
  let T := univ.filter fun i => s i ≠ none
  have hn : T.Nonempty := by
    by_contra ht
    have hz : s = fun _ => none := funext fun i =>
      by_contra fun he => ht ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact hk (hz ▸ zero_key h)
  refine ⟨T.min' hn,(mem_filter.mp (min'_mem T hn)).2,fun j hj => ?_⟩
  by_contra he
  exact hj.not_ge (min'_le _ j (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem sum_cons (f : Code (h+1) → ℝ) :
    ∑ s, f s = ∑ d : Letter, ∑ t : Code h, f (Fin.cons d t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h+1) => Letter)) f,
    Fintype.sum_prod_type]
  rfl

theorem mass_start (i : Fin h) :
    (∑ s : Code h, if Starts s i then ‖weight s‖ else 0) =
      2.295 * 3.295^(h-i.val-1) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    rw [sum_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [starts_zero,Fin.cons_zero,weight_head,Fin.tail_cons,norm_mul,Fin.val_zero,
        Nat.sub_zero,Nat.add_sub_cancel]
      simp_rw [sum_ite_irrel,← mul_sum,total_mass]
      rw [← mass_nonzero,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [ite_mul,zero_mul,sum_const_zero]
    | succ i =>
      simp only [starts_succ,Fin.cons_zero,Fin.tail_cons,weight_head,norm_mul,Fin.val_succ,
        Nat.add_sub_add_right]
      rw [Fintype.sum_option]
      simpa only [amp,norm_one,true_and,one_mul,reduceCtorEq,false_and,if_false,sum_const_zero,
        add_zero] using ih i

theorem group_mass (i : Fin h) :
    (∑ u ∈ group i, ‖hat h u‖) = (3.295-1) * 3.295^(h-i.val-1) := by
  rw [group,sum_image (key_injective h).injOn,sum_filter]
  simp_rw [hat_key]
  rw [mass_start]
  norm_num

end EvenPowerDigits.Spectrum
