import EvenPowerDigits.Higher.Diagonal

/-! Expansion of the normalized 2r-th moment into phases indexed by pairs
of r-tuples. We reverse the order of the h frequencies. -/

namespace EvenPowerDigits.Higher

open Finset
open scoped ComplexConjugate Classical

noncomputable section

def raw (a b m : ℕ) := ∑ j ∈ Ico a (b+1), e ((2:ℝ)^m / 10^j)

def Z (a b m : ℕ) := raw a b m / ((b-a+1:ℕ):ℂ)

theorem raw_reverse {a b h : ℕ} (hab : a ≤ b) (hh : h = b-a+1) (m : ℕ) :
    raw a b m = ∑ i : Fin h, phaseAt b (10^i.val) m := by
  rw [raw,sum_Ico_eq_sum_range,show b+1-a=h by omega,← sum_range_reflect,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold phaseAt
  push_cast
  have he : b = a+(h-1-i.val)+i.val := by omega
  have he' : (10:ℝ)^b = 10^(a+(h-1-i.val)) * 10^i.val := by rw [← pow_add,← he]
  rw [he']
  congr 1
  field_simp

theorem exp_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    e (∑ i ∈ s, g i) = ∏ i ∈ s, e (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,e_add,ih]

theorem raw_pow {a b h : ℕ} (hab : a ≤ b) (hh : h = b-a+1) (r m : ℕ) :
    raw a b m ^ r = ∑ x : Tuple r h, phaseAt b (code x) m := by
  rw [raw_reverse hab hh,Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  simp only [code,phaseAt,Int.cast_sum,sum_mul,exp_sum]

theorem phase_product (b m : ℕ) (u v : ℤ) :
    phaseAt b u m * conj (phaseAt b v m) = phaseAt b (u-v) m := by
  have hc (x : ℝ) : conj (e x) = e (-x) := by
    unfold e
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring_nf
  unfold phaseAt
  rw [hc,← e_add]
  push_cast
  ring_nf

theorem raw_norm {a b h : ℕ} (hab : a ≤ b) (hh : h = b-a+1) (r m : ℕ) :
    ((‖raw a b m‖^(2*r):ℝ):ℂ) = ∑ p : Pair r h, phaseAt b (F p) m := by
  rw [pow_mul,Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,mul_pow,← map_pow,raw_pow hab hh,map_sum,sum_mul,
    Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => phase_product b m (code x) (code y)

theorem raw_deviation {a b h : ℕ} (hab : a ≤ b) (hh : h = b-a+1) (r : ℕ) (E : Finset ℕ) :
    (((∑ m ∈ E, ‖raw a b m‖^(2*r)) - (E.card:ℝ) * (diagonal r h).card : ℝ) : ℂ) =
    ∑ p : Pair r h,
      ((∑ m ∈ E, phaseAt b (F p) m) - if Same p then (E.card:ℂ) else 0) := by
  rw [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_natCast,sum_sub_distrib,sum_comm (s := univ)]
  congr 1
  · exact sum_congr rfl fun m _ => raw_norm hab hh r m
  rw [← sum_filter,sum_const,nsmul_eq_mul,diagonal,mul_comm]

def moment (a b r : ℕ) (E : Finset ℕ) := (∑ m ∈ E, ‖Z a b m‖^(2*r)) / (E.card:ℝ)

theorem deviation {a b h : ℕ} (hh : h = b-a+1) (r : ℕ) (E : Finset ℕ) (hE : E.Nonempty) :
    moment a b r E - d r h =
    ((∑ m ∈ E, ‖raw a b m‖^(2*r)) - E.card * (diagonal r h).card) /
      ((h:ℝ)^(2*r) * E.card) := by
  have hc : (0:ℝ) < E.card := by exact_mod_cast card_pos.mpr hE
  have h₀ : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  simp only [moment,d,Z,← hh,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  field_simp

end
end EvenPowerDigits.Higher
