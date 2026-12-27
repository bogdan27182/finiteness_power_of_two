import EvenPowerDigits.TwoAdic.Parent
import EvenPowerDigits.Residues

namespace EvenPowerDigits.TwoAdic

noncomputable section

open Finset
open scoped Pointwise Classical

/-- The operator on ℤ_[2] as used in Sections 2 and 6. -/
def T (g : ℤ_[2] → ℝ) (u : ℤ_[2]) :=
  ∑ a : Fin 5, if (2:ℤ_[2]) ∣ u-a.val then g (quotient u a.val) else 0

def Represents (j : ℕ) (g : ℤ_[2] → ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ (u : ℤ_[2]) (x : ℤ), PadicInt.toZModPow j u = (x : ZMod (2^j)) → g u = f x

variable {g h : ℤ_[2] → ℝ} {j : ℕ} {a : ℤ → ℝ}

theorem T_mono (hle : g ≤ h) : T g ≤ T h := by
  intro u
  refine sum_le_sum fun d _ => ?_
  split
  · exact hle _
  exact le_rfl

theorem T_mul (g : ℤ_[2] → ℝ) (c : ℝ) (u : ℤ_[2]) :
    T (fun x => c*g x) u = c*T g u := by
  rw [T,T,mul_sum]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem Represents.apply_T (h : Represents j g a) : Represents (j+1) (T g) (transfer j a) := by
  intro u x hx
  unfold T transfer
  apply sum_congr rfl
  intro d _
  by_cases hd : (2:ℤ) ∣ x - d.val
  · rw [if_pos ((parity hx _).mpr hd),if_pos hd,h _ _ (quotient_rep hx _ hd)]
  rw [if_neg (mt (parity hx _).mp hd),if_neg hd]

/-- Word counts on a 2-adic residue. -/
def F (j : ℕ) (u : ℤ_[2]) :=
  (((words j).filter fun w : ℕ => (w : ZMod (2^j)) = PadicInt.toZModPow j u).card:ℝ)

theorem F_represents (j : ℕ) : Represents j (F j) (fun x => (f j x:ℝ)) := by
  intro u x hx
  change F j u = (f j x:ℝ)
  rw [F,f_eq_card,fiber,Int.cast_natCast,hx]
  congr 2
  refine filter_congr fun w _ => ?_
  rw [← Int.cast_natCast,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

theorem F_zero (u : ℤ_[2]) : F 0 u = 1 := by
  rw [F_represents _ _ _ (rep_eq _ u)]
  simp [f,wordSum,hit]

theorem F_succ (j : ℕ) : F (j+1) = T (F j) := by
  ext u
  have he := rep_eq (j+1) u
  rw [F_represents _ _ _ he,(F_represents j).apply_T _ _ he]
  exact transfer_f j j le_rfl _

theorem iterate_one (j : ℕ) : T^[j] (fun _ => 1) = F j := by
  induction j with
  | zero => exact funext fun x => (F_zero x).symm
  | succ j ih => rw [Function.iterate_succ_apply',ih,F_succ]

theorem compare (L : ℝ) (hl : 0 ≤ L) (lo hi : ℝ)
    (hlo : 0 < lo) (hbound : ∀ u, lo ≤ g u ∧ g u ≤ hi)
    (hT : ∀ u, T g u ≤ L * g u) (j : ℕ) (u : ℤ_[2]) :
    F j u ≤ hi/lo * L^j := by
  have he (n : ℕ) (x : ℤ_[2]) : F n x ≤ (L^n / lo) * g x := by
    induction n generalizing x with
    | zero =>
      rw [F_zero,pow_zero,one_div,inv_mul_eq_div,one_le_div hlo]
      exact (hbound _).1
    | succ n ih =>
      rw [F_succ]
      have h := T_mono (g := F n) (h := fun y => (L^n / lo) * g y) ih x
      rw [T_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (hT x) (by positivity)).trans_eq (by
        rw [pow_succ];ring))
  exact (he _ _).trans ((mul_le_mul_of_nonneg_left (hbound u).2 (by positivity)).trans_eq
    (by ring))

theorem compare_lower (L : ℝ) (hl : 0 ≤ L) (lo hi : ℝ)
    (hhi : 0 < hi) (hbound : ∀ u, lo ≤ g u ∧ g u ≤ hi)
    (hT : ∀ u, L * g u ≤ T g u) (j : ℕ) (u : ℤ_[2]) :
    lo/hi * L^j ≤ F j u := by
  have he (n : ℕ) (x : ℤ_[2]) : (L^n / hi) * g x ≤ F n x := by
    induction n generalizing x with
    | zero =>
      rw [F_zero,pow_zero,one_div,inv_mul_eq_div,div_le_one hhi]
      exact (hbound _).2
    | succ n ih =>
      rw [F_succ]
      have h := T_mono (g := fun y => (L^n / hi) * g y) (h := F n) ih x
      rw [T_mul] at h
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hT x) (by positivity)).trans h)
      rw [pow_succ]
      exact le_of_eq (by ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hbound u).1 (by positivity)).trans (he j u))
  exact le_of_eq (by ring)

end
end EvenPowerDigits.TwoAdic
