import EvenPowerDigits.TwoAdic.Transfer
import EvenPowerDigits.Attained
import EvenPowerDigits.Effective.Extrema
import EvenPowerDigits.Dimension.Decimal

namespace EvenPowerDigits.TwoAdic

noncomputable section

open Finset
open scoped Pointwise Classical

variable {j t : ℕ} {a : ℤ → ℝ} {g : ℤ_[2] → ℝ}

theorem Represents.range_eq (ha : Represents j g a) : Set.range g = Set.range a := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨rep j u,(ha u _ (rep_eq j u)).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨↑x,ha _ _ (map_intCast _ _)⟩

theorem Represents.weaken (ha : Represents j g a) (hj : j ≤ t) : Represents t g a := by
  intro u x hx
  exact ha u x ((cast_eq _ _ _).mpr ((pow_dvd_pow _ hj).trans ((cast_eq _ _ _).mp hx)))

theorem F_pos (j : ℕ) (u : ℤ_[2]) : 0 < F j u := by
  rw [F_represents _ _ _ (rep_eq _ u)]
  exact lt_of_lt_of_le (by positivity) (Effective.word_bounds j _).1

theorem F_eq (j : ℕ) (u : ℤ_[2]) :
    F j u = Dim.five.F j (PadicInt.toZModPow (p := 2) j u) := by
  exact (F_represents j u _ (rep_eq j u)).trans ((Dim.five_F _ _).symm.trans
    (congrArg (Dim.five.F j) (rep_eq j u).symm))

theorem M_eq (j : ℕ) : IsGreatest (Set.range (F j)) (Dim.five.M j) := by
  constructor
  · obtain ⟨x,hx⟩ := Dim.five.attained j
    refine ⟨↑x.val,?_⟩
    rw [F_eq,map_natCast,hx]
    congr 1
    exact ZMod.natCast_zmod_val x
  rintro _ ⟨u,rfl⟩
  rw [F_eq]
  exact Dim.five.F_le _ _

theorem fifth_rep (j a : ℕ) :
    PadicInt.toZModPow j (-(a:ℤ_[2])*(5:ℤ_[2]).inv) =
      (negFifth j a : ZMod (2^j)) := by
  apply (cast_eq _ _ _).mpr
  rw [← five_unit.dvd_mul_left,mul_sub,mul_left_comm,
    PadicInt.mul_inv (PadicInt.isUnit_iff.mp five_unit),mul_one]
  simpa using (cast_dvd j _).mpr (negFifth_spec j a).dvd

theorem actual_end (j : ℕ) :
    ((tested j (range (j+1)) 0).card : ℝ) =
      F j (-(5:ℤ_[2]).inv) + F j (-2*(5:ℤ_[2]).inv) := by
  have h := fifth_rep j 1
  rw [Nat.cast_one,neg_one_mul] at h
  have h' := fifth_rep j 2
  rw [Nat.cast_ofNat] at h'
  rw [F_represents _ _ _ h,F_represents _ _ _ h']
  dsimp only
  exact_mod_cast EvenPowerDigits.actual_end j

/-- Section 6, for an arbitrary positive test vector on a finite level. -/
theorem vector_bound {L : ℝ} (hg : ∀ u, 0 < g u)
    (ht : ∀ u v, PadicInt.toZModPow t u = PadicInt.toZModPow t v → g u = g v)
    (hT : ∀ u, T g u ≤ L * g u) :
    ∃ lo hi, 0 < lo ∧ IsLeast (Set.range g) lo ∧ IsGreatest (Set.range g) hi ∧
      ∀ j, Dim.five.M j ≤ hi/lo * L^j := by
  let v : ZMod (2^t) → ℝ := fun x => g x.val
  have hrep (u) : g u = v (PadicInt.toZModPow t u) :=
    ht _ _ (by rw [map_natCast,ZMod.natCast_zmod_val])
  obtain ⟨x,_,hx⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_max_image univ v univ_nonempty
  have hb (u) : v x ≤ g u ∧ g u ≤ v y := by
    rw [hrep u]
    exact ⟨hx _ (mem_univ _),hy _ (mem_univ _)⟩
  have hl : 0 ≤ L := by
    refine nonneg_of_mul_nonneg_left (le_trans ?_ (hT 0)) (hg 0)
    exact sum_nonneg fun d _ => by split <;> [exact (hg _).le; exact le_rfl]
  refine ⟨v x,v y,hg _,⟨⟨↑x.val,rfl⟩,?_⟩,⟨⟨↑y.val,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact (hb u).1
  · rintro _ ⟨u,rfl⟩
    exact (hb u).2
  intro j
  obtain ⟨u,hu⟩ := (M_eq j).1
  rw [← hu]
  exact compare L hl _ _ (hg _) hb hT j u

/-- Count a word of length t at the finer resolution 2^(t+1). -/
def A (t : ℕ) (u : ℤ_[2]) : ℝ := ((words t).filter fun w : ℕ =>
  (w : ZMod (2^(t+1))) = PadicInt.toZModPow (p := 2) (t+1) u).card

theorem A_represents (t : ℕ) : Represents (t+1) (A t) (fun x => (refined t x : ℝ)) := by
  intro u x hx
  change A t u = (refined t x:ℝ)
  rw [A,refined,hx]
  congr 2
  refine filter_congr fun w _ => ?_
  rw [← Int.cast_natCast,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast

def discrepancy (t : ℕ) (u : ℤ_[2]) : ℝ := A t u - A t (u+2^t)

theorem discrepancy_represents (t : ℕ) :
    Represents (t+1) (discrepancy t) (fun x => (D t x : ℝ)) := by
  intro u x hx
  have ha := A_represents t u x hx
  have hb := A_represents t (u+2^t) (x+2^t) (by simp [hx,map_ofNat])
  simp only [discrepancy,ha,hb,D_refined,Int.cast_sub,Int.cast_natCast]

theorem split (t : ℕ) (u : ℤ_[2]) :
    F t u = A t u + A t (u+2^t) ∧
    T (F t) u = 5/2 * F t u + 1/2 * discrepancy t u := by
  let x := rep (t+1) u
  have hx := rep_eq (t+1) u
  have ha := A_represents t u x hx
  have hb := A_represents t (u+2^t) (x+2^t) (by simp [hx,x,map_ofNat])
  have hd := discrepancy_represents t u x hx
  have hf := (F_represents t).weaken (Nat.le_succ t) u x hx
  have hh := F_represents (t+1) u x hx
  rw [← F_succ,ha,hb,hd,hf,hh]
  dsimp only
  constructor
  · exact_mod_cast f_refined t x
  have h : 2 * (f (t+1) x : ℝ) = 5 * (f t x:ℝ) + (D t x:ℝ) := by
    exact_mod_cast lift_count t x
  linarith only [h]

theorem discrepancy_ratio (t : ℕ) :
    Set.range (fun u => |discrepancy t u| / F t u) =
    Set.range (fun x : ℤ => |2 * (f (t+1) x : ℝ) / f t x - 5|) := by
  apply Represents.range_eq (j := t+1)
  intro u x hx
  have hp := F_pos t u
  have he := (split t u).2
  rw [← F_succ] at he
  have hf := (F_represents t).weaken (Nat.le_succ t) u x hx
  have hh := F_represents (t+1) u x hx
  dsimp only at hf hh ⊢
  rw [← hf,← hh,div_sub' hp.ne',abs_div,abs_of_pos hp]
  congr 2
  linarith only [he]

theorem maximum_19 :
    IsGreatest (Set.range fun u => |discrepancy 19 u| / F 19 u) (677 / 29883391) := by
  rw [discrepancy_ratio]
  exact imbalance_19

theorem uniform_bounds (j : ℕ) (u : ℤ_[2]) :
    27494684/47150286 * 2.499988^j ≤ F j u ∧
    F j u ≤ 47150286/27494684 * 2.500012^j := by
  rw [F_represents _ _ _ (rep_eq _ u)]
  exact Effective.word_bounds j _

end
end EvenPowerDigits.TwoAdic
