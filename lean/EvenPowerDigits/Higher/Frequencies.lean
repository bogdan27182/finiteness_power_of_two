import EvenPowerDigits.Higher.Intervals

/-! Frequencies of pairs of ordered tuples in the higher moments. -/

namespace EvenPowerDigits.Higher

open Finset
open scoped Classical

abbrev Tuple (r h : ℕ) := Fin r → Fin h
abbrev Pair (r h : ℕ) := Tuple r h × Tuple r h

variable {r h : ℕ}

def occurrences (x : Tuple r h) (i : Fin h) := (univ.filter fun j => x j = i).card

def Same (p : Pair r h) := ∀ i, occurrences p.1 i = occurrences p.2 i

def code (x : Tuple r h) : ℤ := ∑ j : Fin r, 10^(x j).val

def F (p : Pair r h) := code p.1 - code p.2

def diff (p : Pair r h) (i : Fin h) : ℤ := (occurrences p.1 i:ℤ) - occurrences p.2 i

noncomputable def diagonal (r h : ℕ) : Finset (Pair r h) := univ.filter Same

noncomputable def d (r h : ℕ) : ℝ := (diagonal r h).card / (h:ℝ)^(2*r)

theorem pairs_card (r h : ℕ) : Fintype.card (Pair r h) = h^(2*r) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_add,two_mul]

theorem occurrences_le (x : Tuple r h) (i : Fin h) : occurrences x i ≤ r :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem code_eq (x : Tuple r h) :
    code x = ∑ i : Fin h, (occurrences x i:ℤ)*10^i.val := by
  rw [code,← sum_fiberwise _ x]
  apply sum_congr rfl
  intro i _
  rw [occurrences,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem F_eq (p : Pair r h) : F p = ∑ i, diff p i * 10^i.val := by
  rw [F,code_eq,code_eq,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (sub_mul _ _ _).symm

theorem F_zero {p : Pair r h} (hp : Same p) : F p = 0 := by
  rw [F_eq]
  exact sum_eq_zero fun i _ => by rw [diff,hp i,sub_self,zero_mul]

/-- At the least index with different multiplicities, the coefficient
is a unit at five for r ≤ 4. -/
theorem first_difference (hr : r ≤ 4) {p : Pair r h} (hp : ¬ Same p) :
    ∃ (i : Fin h) (U : ℤ), diff p i ≠ 0 ∧ (∀ j < i, diff p j = 0) ∧
      F p = 5^i.val * U ∧ ¬5 ∣ U := by
  let D := univ.filter fun i => diff p i ≠ 0
  have hn : D.Nonempty := by
    unfold Same at hp
    push Not at hp
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by unfold diff; omega⟩⟩
  let k := D.min' hn
  have hk : diff p k ≠ 0 := (mem_filter.mp (D.min'_mem hn)).2
  have hunit : ¬ 5 ∣ diff p k := by
    have := occurrences_le p.1 k
    have := occurrences_le p.2 k
    unfold diff at *
    omega
  have he : (10:ℤ)^(k.val+1) ∣ ∑ i ∈ univ.erase k, diff p i * 10^i.val := by
    apply dvd_sum
    intro i hi
    have hne := (mem_erase.mp hi).1
    by_cases h : diff p i = 0
    · simp [h]
    have hki : k ≤ i := D.min'_le i (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show k.val+1 ≤ i.val by omega)) _
  obtain ⟨u,hu⟩ := he
  have hearly (j : Fin h) (hj : j < k) : diff p j = 0 :=
    by_contra fun hh => hj.not_ge (D.min'_le j (mem_filter.mpr ⟨mem_univ _,hh⟩))
  refine ⟨k,2^k.val * (diff p k + 10*u),hk,hearly,?_,Lift.unit_mul (Lift.unit_two _) (by omega)⟩
  rw [F_eq,← add_sum_erase _ _ (mem_univ k),hu,pow_succ,
    show (10:ℤ)^k.val = 2^k.val * 5^k.val by rw [← mul_pow]; norm_num]
  ring

theorem valuation (hr : r ≤ 4) {p : Pair r h} (hp : ¬ Same p) :
    ∃ (i : Fin h) (U : ℤ), F p = 5^i.val * U ∧ ¬5 ∣ U := by
  obtain ⟨i,U,_,_,he,hu⟩ := first_difference hr hp
  exact ⟨i,U,he,hu⟩

end EvenPowerDigits.Higher
