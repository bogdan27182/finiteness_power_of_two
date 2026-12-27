module

public import EvenPowerDigits.Dimension.Join
public import EvenPowerDigits.Dimension.Rates
public import EvenPowerDigits.Dimension.Growth

@[expose] public section


/-! Maxima, moments, and uniform bounds on the unnormalized residue tree. -/

namespace EvenPowerDigits.Dim.System

noncomputable section

open Finset Filter Real
open scoped Topology

variable (S : System) {q : ℝ}

theorem D_pos : 0 < (S.D.card:ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) S.many

theorem P_pos : 0 < (S.P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)

theorem P_log : 0 < log S.P := log_pos (by exact_mod_cast S.P_large)

theorem F_zero : S.F 0 0 = 1 := by simp [F, fiber, words, language, filter_singleton]

def M (n : ℕ) := univ.sup' univ_nonempty (S.F n)

def Q (q : ℝ) (n : ℕ) := ∑ x, S.F n x ^ q

theorem F_le (n : ℕ) (x : Level S.P n) : S.F n x ≤ S.M n := le_sup' _ (mem_univ x)

theorem attained (n : ℕ) : ∃ x, S.M n = S.F n x := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup' univ_nonempty (S.F n)
  exact ⟨x,h⟩

theorem M_one (n : ℕ) : 1 ≤ S.M n := by
  have hw : (S.words n).Nonempty := by
    rw [← card_pos, words_card]
    exact pow_pos (by have := S.many; omega) _
  obtain ⟨w,hw⟩ := hw
  refine le_trans ?_ (S.F_le n w)
  unfold F
  exact_mod_cast (show 1 ≤ (S.fiber n w).card from
    card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩)

theorem F_below (n m : ℕ) (x : Level S.P (n+m)) :
    S.F (n+m) x ≤ S.F n (proj n x) * S.M m := by
  obtain ⟨⟨a,y⟩,rfl⟩ := (S.target_bijective n m).2 x
  rw [proj_target,F_target]
  refine (sum_le_sum fun w (_ : w ∈ S.fiber n a) => S.F_le m (y-S.offset n m w)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem F_above (n m : ℕ) (a : Level S.P n) :
    ∑ y : Level S.P (n+m) with proj n y = a, S.F (n+m) y =
      S.F n a * S.D.card^m := by
  rw [sum_filter,← S.sum_targets]
  simp only [proj_target,← ite_sum_zero, F_marginal, sum_ite_eq',mem_univ, if_true]

theorem M_sub : Submult S.M := by
  refine ⟨S.M_one,fun n m => ?_⟩
  obtain ⟨x,h⟩ := S.attained (n+m)
  rw [h]
  exact (S.F_below n m x).trans (mul_le_mul_of_nonneg_right (S.F_le _ _)
    (zero_le_one.trans (S.M_one _)))

theorem M_Q (_hq : 1 < q) (n : ℕ) : S.M n ^ q ≤ S.Q q n := by
  obtain ⟨x,h⟩ := S.attained n
  rw [h]
  exact single_le_sum (f := fun z => S.F n z ^ q)
    (fun z _ => rpow_nonneg (S.F_nonneg _ _) _) (mem_univ x)

theorem Q_M (hq : 1 < q) (n : ℕ) :
    S.Q q n ≤ S.M n ^ (q-1) * (S.D.card:ℝ)^n := by
  rw [← S.F_total n, mul_sum]
  apply sum_le_sum
  intro x _
  have hx := S.F_nonneg n x
  rcases hx.eq_or_lt with he|hx
  · rw [← he,mul_zero,Real.zero_rpow (by linarith : q ≠ 0)]
  have he := rpow_le_rpow hx.le (S.F_le n x) (show 0 ≤ q-1 by linarith)
  conv_lhs => rw [show q = q-1+1 by ring,rpow_add hx,rpow_one]
  exact mul_le_mul_of_nonneg_right he hx.le

theorem local_moment (hq : 1 < q) (n m : ℕ) (a : Level S.P n) :
    ∑ y : Level S.P m, S.F (n+m) (S.target a y)^q ≤ S.F n a ^ q * S.Q q m := by
  simp_rw [F_target]
  exact integral_of_mixture hq (S.fiber n a) (fun w y => S.F m (y-S.offset n m w))
    (fun _ _ _ => S.F_nonneg _ _) (S.Q q m) (fun w _ =>
      (Equiv.subRight (S.offset n m w)).sum_comp (fun z => S.F m z ^ q))

theorem Q_sub (hq : 1 < q) : Submult (S.Q q) := by
  refine ⟨fun n => (one_le_rpow (S.M_one _) (by linarith)).trans (S.M_Q hq n),fun n m => ?_⟩
  rw [Q,← S.sum_targets]
  refine (sum_le_sum fun a _ => S.local_moment hq n m a).trans_eq ?_
  rw [← sum_mul]
  rfl

def ν := S.M_sub.rate

theorem ν_nonneg : 0 ≤ S.ν := S.M_sub.nonneg

theorem M_mean (n : ℕ) : (S.D.card:ℝ)^n ≤ (S.P:ℝ)^n * S.M n := by
  rw [← S.F_total]
  refine (sum_le_sum (s := univ) (fun x _ => S.F_le n x)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card,Nat.cast_pow]

theorem ν_mean : log S.D.card - log S.P ≤ S.ν := by
  apply ge_of_tendsto S.M_sub.tends
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := log_le_log (pow_pos S.D_pos _) (S.M_mean n)
  rw [log_mul (pow_pos S.P_pos _).ne' (S.M_sub.pos _).ne',log_pow,log_pow] at h
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by linarith)

theorem tree_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C, TreeBounds S.P S.F (S.ν+ε) (log S.D.card) C := by
  obtain ⟨C,_,hC⟩ := S.M_sub.uniform hε
  refine ⟨C,S.F_nonneg,S.F_zero,?_,?_⟩
  · intro t u hu z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.cast_add,add_sub_cancel_left]
    exact (S.F_below t m z).trans (mul_le_mul_of_nonneg_left (hC m) (S.F_nonneg _ _))
  · intro t u hu z
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.cast_add,add_sub_cancel_left,F_above,mul_comm (log _),exp_nat_mul,exp_log S.D_pos]

end
end EvenPowerDigits.Dim.System
