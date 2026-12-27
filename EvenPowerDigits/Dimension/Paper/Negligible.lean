module

public import EvenPowerDigits.Dimension.Paper.Dyadic

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

theorem power_le_total {G : Type*} [Fintype G] {f : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    {q : ℕ} (hq : 2 ≤ q) : powerSum q f ≤ (∑ z, f z)^q := by
  let a := ∑ z, f z
  have hh (x : G) : f x ≤ a := single_le_sum (f := f) (fun _ _ => hf _) (mem_univ _)
  have he (x : ℝ) : x^q = x^(q-1) * x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he a,mul_sum]
  exact sum_le_sum fun z _ => by
    rw [he (f z)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf z) (hh z) _) (hf z)

variable {p M q : ℕ} [NeZero p] {B : Finset (Level p M)} {f : Level p M → ℝ} {a : ℝ}

theorem power_uniform (hf : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1) (hq : 2 ≤ q) :
    (p:ℝ)^(-((q:ℝ)-1)*M) ≤ powerSum q f := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hh := jensen_nat hq univ f (fun z _ => hf z)
  rw [ht,one_pow,card_univ,ZMod.card,Nat.cast_pow] at hh
  rw [neg_mul,rpow_neg hp.le,inv_le_iff_one_le_mul₀ (by positivity),mul_comm _ (M:ℝ),
    rpow_natCast_mul hp.le,show (q:ℝ)-1 = ↑(q-1:ℕ) by rw [Nat.cast_sub (by omega),Nat.cast_one],
    rpow_natCast,mul_comm]
  exact hh

theorem norm_uniform (hf : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1) (hq : 2 ≤ q) :
    (p:ℝ)^(-M*(1-1/(q:ℝ))) ≤ normQ q f := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hq' := zero_lt_one.trans (order_gt hq)
  have hh := rpow_le_rpow (by positivity) (power_uniform hf ht hq) (by positivity : 0 ≤ 1/(q:ℝ))
  rw [← rpow_mul hp.le] at hh
  refine le_trans ?_ hh
  exact le_of_eq (by congr 1; field_simp)

/-- Use 2pM dyadic ranges, enough to reach below p^(-2M). -/
def bins (p M : ℕ) := p * (2*M)

omit [NeZero p] in
theorem last_edge (hp : 0 < p) (M : ℕ) : edge (bins p M) ≤ (p:ℝ)^(-2*(M:ℝ)) := by
  have hm : (0:ℝ) < p := by exact_mod_cast hp
  have h : (p:ℝ) ≤ 2^p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [edge,bins,pow_mul,neg_mul,rpow_neg hm.le,← Nat.cast_ofNat (n := 2),
    ← Nat.cast_mul,rpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le h _)

theorem tiny_total (ha : a ≤ (p:ℝ)^(-2*(M:ℝ))) (f : Level p M → ℝ) :
    ∑ x, restrict (tiny f a) f x ≤ (p:ℝ)^(-(M:ℝ)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hu (x : Level p M) : restrict (tiny f a) f x ≤ (p:ℝ)^(-2*(M:ℝ)) := by
    unfold restrict
    split
    · rename_i h
      exact (mem_filter.mp h).2.trans ha
    positivity
  refine (sum_le_sum (fun x _ => hu x)).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,← rpow_natCast,← rpow_add hp]
  congr 1
  ring

theorem tiny_power (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (ha : a ≤ (p:ℝ)^(-2*(M:ℝ))) :
    powerSum q (smooth B (restrict (tiny f a) f)) ≤ ((p:ℝ)^(-(M:ℝ)))^q := by
  refine (power_le_total (smooth_nonneg B (restrict_nonneg _ hf)) hq).trans ?_
  rw [smooth_total hB]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => restrict_nonneg _ hf _) (tiny_total ha f) _

theorem tiny_norm (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (ha : a ≤ (p:ℝ)^(-2*(M:ℝ))) :
    normQ q (smooth B (restrict (tiny f a) f)) ≤ (p:ℝ)^(-(M:ℝ)) := by
  have hh : 0 ≤ powerSum q (smooth B (restrict (tiny f a) f)) :=
    sum_nonneg fun _ _ => pow_nonneg (smooth_nonneg _ (restrict_nonneg _ hf) _) _
  unfold normQ
  rw [one_div]
  refine (rpow_le_rpow hh (tiny_power hq hB hf ha) (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq ?_
  exact pow_rpow_inv_natCast (by positivity) (by omega)

theorem tiny_relative (hq : 2 ≤ q) (hB : B.Nonempty) (hf : ∀ x, 0 ≤ f x)
    (ht : ∑ x, f x = 1) :
    powerSum q (smooth B (piece f (bins p M) 0)) ≤ (p:ℝ)^(-(M:ℝ)) * powerSum q f := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  refine (tiny_power hq hB hf (last_edge hp M)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (power_uniform hf ht hq) (by positivity)))
  rw [← rpow_mul_natCast hp'.le,← rpow_add hp']
  exact le_of_eq (by congr 1;ring)

end
end EvenPowerDigits.Dim.Paper
