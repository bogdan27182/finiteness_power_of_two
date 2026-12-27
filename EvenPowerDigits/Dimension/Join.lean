module

public import EvenPowerDigits.Dimension.Digits
public import EvenPowerDigits.Dimension.Moments

@[expose] public section


/-! Splitting the words at depth n. The last coordinate in the target
parametrization is multiplied by the unit c^n. This makes the conditional
distribution a sum of translates of the original word counts. -/

namespace EvenPowerDigits.Dim

open Finset

variable {P n m : ℕ} [NeZero P]

def join (x : Level P n) (y : Level P m) : Level P (n+m) :=
  ↑(x.val + P^n*y.val)

@[simp] theorem proj_join (x : Level P n) (y : Level P m) :
    proj n (join x y) = x := by
  rw [join,proj_nat (Nat.le_add_right n m),Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]

theorem join_inj {x u : Level P n} {y v : Level P m} :
    join x y = join u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have hh := congrArg (proj n) h
    rw [proj_join,proj_join] at hh
    subst u
    refine ⟨rfl,?_⟩
    rw [join,join,ZMod.natCast_eq_natCast_iff,pow_add] at h
    have hp : P^n ≠ 0 := NeZero.ne _
    have hv := Nat.ModEq.mul_left_cancel' hp (Nat.ModEq.add_left_cancel' x.val h)
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv
  · rintro ⟨rfl,rfl⟩
    rfl

omit [NeZero P] in
theorem join_nat (x y : ℕ) :
    join (x : Level P n) (y : Level P m) = ↑(x % P^n + P^n*y) := by
  rw [join,ZMod.val_natCast,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff,pow_add]
  exact ((Nat.mod_modEq _ _).mul_left' _).add_left _

namespace System

variable (S : System)

def unitPow (n m : ℕ) : (Level S.P m)ˣ :=
  ZMod.unitOfCoprime (S.c^n) (((S.unit.symm.pow_left n).pow_right S.e).pow_right m)

theorem unitPow_val (n m : ℕ) : (S.unitPow n m : Level S.P m) = ↑(S.c^n) :=
  ZMod.coe_unitOfCoprime _ _

def offset (n m : ℕ) (x : ℕ) : Level S.P m :=
  ↑(S.unitPow n m)⁻¹ * (↑(x / S.P^n) : Level S.P m)

def target (a : Level S.P n) (y : Level S.P m) : Level S.P (n+m) :=
  join a (↑(S.unitPow n m) * y)

@[simp] theorem proj_target (a : Level S.P n) (y : Level S.P m) :
    proj n (S.target a y) = a := proj_join _ _

theorem target_inj {a b : Level S.P n} {y z : Level S.P m} :
    S.target a y = S.target b z ↔ a = b ∧ y = z := by
  rw [target,target,join_inj,Units.mul_right_inj]

theorem target_bijective (n m : ℕ) :
    Function.Bijective (fun p : Level S.P n × Level S.P m => S.target p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h => Prod.ext ((S.target_inj.mp h).1) ((S.target_inj.mp h).2),?_⟩
  rw [Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,pow_add]

theorem sum_targets (n m : ℕ) (g : Level S.P (n+m) → ℝ) :
    ∑ a : Level S.P n, ∑ y : Level S.P m, g (S.target a y) = ∑ x, g x := by
  have hh := (Equiv.ofBijective _ (S.target_bijective n m)).sum_comp g
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem target_nat (n m : ℕ) (x z : ℕ) :
    S.target (x : Level S.P n) (S.offset n m x + (z:Level S.P m)) = ↑(x + S.base^n*z) := by
  rw [target,mul_add,offset,Units.mul_inv_cancel_left,unitPow_val,
    ← Nat.cast_mul,← Nat.cast_add,join_nat,base,mul_pow]
  congr 1
  rw [mul_add, ← add_assoc, Nat.mod_add_div,mul_assoc]

theorem target_iff (a : Level S.P n) (y : Level S.P m) (x z : ℕ) :
    ((x + S.base^n*z : ℕ) : Level S.P (n+m)) = S.target a y ↔
      (x:Level S.P n) = a ∧ (z:Level S.P m) = y - S.offset n m x := by
  rw [← S.target_nat n m,S.target_inj, add_comm,eq_sub_iff_add_eq]

/-- The finite conditional convolution, with multiplicities allowed. -/
theorem F_target (a : Level S.P n) (y : Level S.P m) :
    S.F (n+m) (S.target a y) =
      ∑ w ∈ S.fiber n a, S.F m (y-S.offset n m w) := by
  simp only [F,fiber,indicator_sum,words]
  rw [language_sum S.base_pos,sum_filter]
  apply sum_congr rfl
  intro x _
  simp_rw [S.target_iff]
  by_cases h : (x:Level S.P n) = a <;> simp [h]

theorem F_marginal (a : Level S.P n) (m : ℕ) :
    ∑ y : Level S.P m, S.F (n+m) (S.target a y) = S.F n a * S.D.card^m := by
  simp_rw [F_target]
  rw [sum_comm]
  have hh (w : ℕ) : ∑ y : Level S.P m, S.F m (y-S.offset n m w) = (S.D.card:ℝ)^m :=
    ((Equiv.subRight (S.offset n m w)).sum_comp _).trans (S.F_total m)
  simp_rw [hh]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem offset_injective (h : S.base^n ≤ S.P^(n+m)) (a : Level S.P n) :
    Set.InjOn (S.offset n m) ↑(S.fiber n a) := by
  have hn : 0 < S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  have he (x : ℕ) (hx : x ∈ S.fiber n a) : x / S.P^n < S.P^m := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
    exact ((mem_language.mp (mem_filter.mp hx).1).1).trans_le h
  intro x hx z hz hh
  rw [offset,offset,Units.mul_right_inj,ZMod.natCast_eq_natCast_iff] at hh
  have hv := hh.eq_of_lt_of_lt (he x hx) (he z hz)
  have hr : x % S.P^n = z % S.P^n :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  exact (Nat.mod_add_div _ (S.P^n)).symm.trans (by rw [hr,hv,Nat.mod_add_div])

theorem F_convolution (h : S.base^n ≤ S.P^(n+m)) (a : Level S.P n) (y : Level S.P m) :
    S.F (n+m) (S.target a y) =
      convolution ((S.fiber n a).image (S.offset n m)) (S.F m) y := by
  rw [F_target,convolution,sum_image (S.offset_injective h a)]


end System
end EvenPowerDigits.Dim
