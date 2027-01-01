module

public import EvenPowerDigits.Dimension.Prelim
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section


/-! Conditional ball probabilities and separation of the integer words. -/

namespace EvenPowerDigits.Dim.System

noncomputable section

open Finset Real

variable (S : System) {t u n : ℕ}

theorem split_mass (n t u : ℕ) (h : u ≤ S.e*(n+t)) (x : Level S.p u) :
    S.mass u x =
      (∑ w ∈ S.words n, (∑ z ∈ S.words t,
        if ((w + S.base^n*z : ℕ) : Level S.p u) = x then (1:ℝ) else 0) /
        (S.D.card:ℝ)^t) / (S.D.card:ℝ)^n := by
  rw [← S.prefix_eq h,prefixMass,hits,words,language_sum S.base_pos,
    ← sum_div,div_div,pow_add,mul_comm ((S.D.card:ℝ)^t)]

/-- The mass on a cyclic quotient is a mixture over prefixes. -/
theorem mass_convolution (n t : ℕ) (x : Level S.p t) :
    S.mass t x =
      (∑ w ∈ S.words n, ∑ y : Level S.p t,
        if (w : Level S.p t) + S.base^n*y = x then S.mass t y else 0) / (S.D.card:ℝ)^n := by
  rw [S.split_mass n t t ((Nat.le_add_left _ _).trans (S.depth_le _))]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [← sum_fiberwise _ (fun z : ℕ => (z:Level S.p t)),sum_div]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [mass,prefixMass,hits,← sum_filter]
  split_ifs with h
  · congr 1
    apply sum_congr rfl
    intro z hz
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,(mem_filter.mp hz).2,if_pos h]
  · rw [sum_eq_zero,zero_div]
    intro z hz
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,(mem_filter.mp hz).2,if_neg h]

theorem tails_equal {w y z : ℕ} (h :
    ((w + S.base^n*y : ℕ) : Level S.p (S.e*n+t)) = ↑(w + S.base^n*z)) :
    (y:Level S.p t) = z := by
  rw [ZMod.natCast_eq_natCast_iff,pow_add,base,P,mul_pow,← pow_mul,
    mul_assoc,mul_assoc] at h
  have hh := Nat.ModEq.mul_left_cancel' (pow_ne_zero _ S.prime.ne_zero)
    (Nat.ModEq.add_left_cancel' w h)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.cancel_left_of_coprime ((S.unit.pow_left t).pow_right n) hh)

theorem one_prefix_bound (n t w : ℕ) (x : Level S.p (S.e*n+t)) :
    (∑ z ∈ S.words t, if ((w+S.base^n*z : ℕ) : Level S.p (S.e*n+t)) = x then
      (1:ℝ) else 0) / (S.D.card:ℝ)^t ≤
      (if (w : Level S.p (S.e*n)) = proj (S.e*n) x then (1:ℝ) else 0) * S.maxMass t := by
  by_cases h : ∃ z ∈ S.words t, ((w+S.base^n*z : ℕ) : Level S.p (S.e*n+t)) = x
  · obtain ⟨z,_,rfl⟩ := h
    have hz : (↑(S.base^n) : Level S.p (S.e*n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (S.tail_dvd le_rfl)
    conv_rhs => rw [proj_nat (Nat.le_add_right _ _),Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero,
      if_pos rfl,one_mul]
    refine le_trans ?_ (S.mass_le t (z:Level S.p t))
    unfold mass prefixMass hits
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro y _
    split_ifs with hy he he
    · exact le_rfl
    · exact (he (S.tails_equal hy)).elim
    · exact zero_le_one
    · exact le_rfl
  push Not at h
  rw [sum_eq_zero (fun z hz => if_neg (h z hz)),zero_div]
  have := S.max_pos t
  split <;> positivity

theorem deep_bound (n t : ℕ) (x : Level S.p (S.e*n+t)) :
    S.mass (S.e*n+t) x ≤ S.mass (S.e*n) (proj (S.e*n) x) * S.maxMass t := by
  rw [S.split_mass n t _ (by rw [Nat.mul_add]; exact Nat.add_le_add_left (S.depth_le _) _),
    ← S.prefix_eq (le_refl (S.e*n)),prefixMass,hits,div_mul_eq_mul_div,sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => S.one_prefix_bound n t w x)
    (by positivity)

/-- Relative mass bound for nested residue classes. -/
theorem relative_bound (h : t ≤ u) (x : Level S.p u) :
    S.mass u x ≤ S.mass t (proj t x) * S.maxMass (u - S.e * (t ⌈/⌉ S.e)) := by
  let k := t ⌈/⌉ S.e
  have ht : t ≤ S.e*k := (ceilDiv_le_iff_le_mul S.exponent).mp le_rfl
  rcases le_total u (S.e*k) with hu|hu
  · rw [Nat.sub_eq_zero_of_le hu,S.max_zero,mul_one]
    exact S.refine_le h x
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_sub_cancel_left]
  refine (S.deep_bound k l x).trans (mul_le_mul_of_nonneg_right ?_ (S.max_pos l).le)
  simpa only [proj_proj ht] using S.refine_le ht (proj (S.e*k) x)

/-- A unit only permutes the residue classes, compatibly across levels. -/
theorem unit_bound (h : t ≤ u) (a : (Level S.p u)ˣ)
    (b : (Level S.p t)ˣ) (hab : proj t (a:Level S.p u) = b)
    (x : Level S.p u) (y : Level S.p t) (hxy : proj t x = y)
    (hy : 0 < S.mass t (↑b⁻¹*y)) :
    S.mass u (↑a⁻¹*x) / S.mass t (↑b⁻¹*y) ≤ S.maxMass (u - S.e*(t ⌈/⌉ S.e)) := by
  have he : proj t ((↑a⁻¹ : Level S.p u)*x) = (↑b⁻¹:Level S.p t)*y := by
    rw [← Units.mul_right_inj b,Units.mul_inv_cancel_left,← hab,← hxy,
      proj_hom h,proj_hom h,proj_hom h,← map_mul,Units.mul_inv_cancel_left]
  rw [div_le_iff₀' hy,← he]
  exact S.relative_bound h _

def separatedDepth := ⌈logb S.p S.base⌉₊ + 1

theorem separatedDepth_lt : S.base < S.p^S.separatedDepth := by
  have hb : (0:ℝ) < S.base := by exact_mod_cast S.base_pos
  have hc : logb S.p S.base < (S.separatedDepth:ℝ) := by
    unfold separatedDepth
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have := (Real.logb_lt_iff_lt_rpow S.prime_gt hb).mp hc
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

/-- Separation of words at a fixed depth, including the empty word. -/
theorem separated (n : ℕ) :
    Set.InjOn (fun w : ℕ => (w : Level S.p (S.separatedDepth*n))) ↑(S.words n) := by
  have ht (w) (hw : w ∈ S.words n) : w < S.p^(S.separatedDepth*n) := by
    rw [pow_mul]
    exact (mem_language.mp hw).1.trans_le (Nat.pow_le_pow_left S.separatedDepth_lt.le n)
  intro x hx y hy he
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (ht x hx) (ht y hy)

end
end EvenPowerDigits.Dim.System
