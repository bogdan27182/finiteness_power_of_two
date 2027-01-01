module

public import EvenPowerDigits.Dimension.Conditional

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) (n : ℕ) {t u : ℕ}

def scaling (t : ℕ) : (Level S.p t)ˣ :=
  ZMod.unitOfCoprime (S.c^n) ((S.unit.symm.pow_left n).pow_right t)

theorem scaling_val (t : ℕ) : (scaling S n t : Level S.p t) = ↑(S.c^n) :=
  ZMod.coe_unitOfCoprime _ _

def undo (t : ℕ) := ((scaling S n t)⁻¹).mulLeft

theorem undo_apply (t : ℕ) (x : Level S.p t) :
    undo S n t x = (↑(scaling S n t)⁻¹:Level S.p t)*x := rfl

theorem undo_proj (h : t ≤ u) (x : Level S.p u) :
    proj t (undo S n u x) = undo S n t (proj t x) := by
  have he : proj t (scaling S n u : Level S.p u) = scaling S n t := by
    rw [scaling_val,scaling_val,proj_nat h]
  rw [undo_apply,undo_apply,← Units.mul_right_inj (scaling S n t),Units.mul_inv_cancel_left,
    ← he,proj_hom h,proj_hom h,proj_hom h,← map_mul,Units.mul_inv_cancel_left]

/-- λ_t, the projection of the tail after removing the factor p^(en). -/
def tail (t : ℕ) (x : Level S.p t) := S.mass t (undo S n t x)

theorem tail_nonneg (t : ℕ) (x : Level S.p t) : 0 ≤ tail S n t x := S.mass_nonneg _ _

theorem tail_total (t : ℕ) : ∑ x, tail S n t x = 1 :=
  (Equiv.sum_comp (undo S n t) (S.mass t)).trans (S.total t)

theorem tail_moment (q : ℕ) (t : ℕ) :
    ∑ x, tail S n t x ^ q = S.moment q t := by
  unfold tail System.moment
  simp only [rpow_natCast]
  exact Equiv.sum_comp (undo S n t) (fun x => S.mass t x ^ q)

theorem tail_refine (h : t ≤ u) (x : Level S.p t) :
    ∑ y : Level S.p u with proj t y = x, tail S n u y = tail S n t x := by
  unfold tail
  rw [← S.refine_mass h,sum_filter,sum_filter]
  refine Fintype.sum_equiv (undo S n u) _ _ fun y => ?_
  simp only [undo_proj S n h, (undo S n t).injective.eq_iff]

theorem tail_mono (h : t ≤ u) (x : Level S.p u) :
    tail S n u x ≤ tail S n t (proj t x) := by
  unfold tail
  rw [← undo_proj S n h]
  exact S.refine_le h _

theorem tail_bound (h : t ≤ u) (x : Level S.p u) :
    tail S n u x ≤ tail S n t (proj t x) * S.maxMass (u - S.e * (t ⌈/⌉ S.e)) := by
  unfold tail
  rw [← undo_proj S n h]
  exact S.relative_bound h _

end
end EvenPowerDigits.Dim.Paper
