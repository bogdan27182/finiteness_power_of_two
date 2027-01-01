module

public import EvenPowerDigits.Dimension.Paper.Scale
public import EvenPowerDigits.Dimension.BalogSzemeredi
public import EvenPowerDigits.Dimension.Plunnecke

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real Filter
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G}

def fraction (A B : Finset G) := energy A B / (A.card * (B.card:ℝ)^2)

theorem fraction_upper (A B : Finset G) : fraction A B ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have he := sum_le_sum (s := B) (fun b _ => sum_le_sum (s := B)
    (fun c _ => overlap_le A (b-c)))
  rw [energy]
  refine he.trans_eq ?_
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem fraction_eq (hA : A.Nonempty) (hB : B.Nonempty) :
    fraction A B * A.card * B.card^2 = energy A B := by
  have ha := size_pos hA
  have hb := size_pos hB
  rw [fraction,mul_assoc,div_mul_cancel₀ _ (by positivity)]

variable {p a ε : ℝ} {M k r : ℕ}

theorem choose_r (hk : 1 ≤ k) (hε : 0 < ε) : ∃ r : ℕ, 1 ≤ r ∧ 4*(k:ℝ)/r < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4*(k:ℝ)/ε)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hr' : (0:ℝ) < r := lt_trans (by positivity) hr
  exact ⟨r,Nat.cast_pos.mp hr',(div_lt_iff₀ hr').mpr ((div_lt_iff₀' hε).mp hr)⟩

/-- Uniform in the energy fraction above the specified small lower bound. -/
theorem fixed_cost (hp : 1 < p) (ha : 0 < a) (hr : 1 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ᶠ M : ℕ in atTop, ∀ b : ℝ, p^(-δ*M) ≤ b → b ≤ 1 →
      2 * cost b r ≤ p^(a*M) := by
  let c := (32:ℕ)^r
  let δ := (a/2)/c
  have hc : (1:ℝ) ≤ c := by unfold c;exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (32:ℕ)))
  have hc' := zero_lt_one.trans_le hc
  have hd : 0 < δ := by unfold δ;positivity
  have he : δ*c = a/2 := div_mul_cancel₀ _ hc'.ne'
  have hp' := zero_lt_one.trans hp
  refine ⟨δ,hd,(le_mul_of_one_le_right hd.le hc).trans (he.le.trans (half_le_self ha.le)),?_⟩
  filter_upwards [absorb_const hp (half_pos ha) (2*32^c)] with M hM
  intro b hb hb'
  have hpos := (rpow_pos_of_pos hp' _).trans_le hb
  have h₁ : 32/b ≤ 32*p^(δ*M) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb).trans_eq ?_
    rw [neg_mul,rpow_neg hp'.le,div_inv_eq_mul]
  have h₂ : cost b r ≤ (32*p^(δ*M))^c :=
    (cost_upper hpos hb' hr).trans (pow_le_pow_left₀ (by positivity) h₁ _)
  refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_pow,← mul_assoc,← rpow_mul_natCast hp'.le]
  refine (mul_le_mul_of_nonneg_right hM.le (by positivity)).trans_eq ?_
  rw [← rpow_add hp']
  congr 1
  linarith only [congrArg (fun x : ℝ => x*M) he]

theorem power_rate (hp : 1 < p) (hr : 1 ≤ r) (hk : 4*(k:ℝ)/r < ε)
    (ha : a*k ≤ ε/2) {b : ℝ} (hb : 0 < b) (h : 2*cost b r ≤ p^(a*M)) :
    (2*(cost b r * (p^((M:ℝ)/r))^(4:ℕ)))^k ≤ p^(3*ε*M/2) := by
  have hp' := zero_lt_one.trans hp
  have hc : 0 < cost b r := by unfold cost;positivity
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  rw [← mul_assoc]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right h (by positivity)) k).trans ?_
  rw [← rpow_mul_natCast hp'.le,← rpow_add hp',← rpow_mul_natCast hp'.le,Nat.cast_ofNat]
  refine rpow_le_rpow_of_exponent_le hp.le ?_
  rw [show (a*M+(M:ℝ)/r*4)*k = (a*k+4*k/r)*M by ring]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add ha hk.le) (Nat.cast_nonneg M)]

end
end EvenPowerDigits.Dim.Paper
