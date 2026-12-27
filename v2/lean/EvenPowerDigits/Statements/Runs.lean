import EvenPowerDigits.Questions.Alphabet

namespace EvenPowerDigits.Statements

noncomputable section

open Finset
open scoped Pointwise Classical

theorem one_two_iff (x : ℕ) :
    oneTwo x ↔ ∀ d ∈ (10:ℕ).digits x, d = 1 ∨ d = 2 := by
  have he (i : ℕ) (hi : i < ((10:ℕ).digits x).length) :
      digit x i = ((10:ℕ).digits x)[i] := by
    rw [digit,← Nat.getD_digits _ _ (by decide : 2 ≤ 10),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  constructor
  · intro h d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    rw [← he i hi]
    exact h i ((Nat.lt_digits_length_iff (by decide) _).mp hi)
  intro h i hi
  have hi' := (Nat.lt_digits_length_iff (by decide) _).mpr hi
  rw [he i hi']
  exact h _ (List.getElem_mem hi')

def runCount (l : List ℕ) :=
  {i : ℕ | l.getD i 0 ≠ 0 ∧ (i = 0 ∨ l.getD (i-1) 0 = 0)}.ncard

theorem runCount_eq (u : ℕ) : runCount ((5:ℕ).digits u) = runs u := by
  simp only [runCount,runs,runStarts,Nat.getD_digits _ _ (by decide : 2 ≤ 5)]

variable {u v : ℕ}

/-- The exact separation in Proposition 7.2. The decimal length of the
smaller solution fixes the entire initial segment of the larger one. -/
theorem separated (hu : 2 ≤ u) (hv : u < v)
    (hx : oneTwo (2^(1+4*u))) (hy : oneTwo (2^(1+4*v))) :
    let j := ((10:ℕ).digits (2^(1+4*u))).length
    ∃ r k : ℕ, 0 < r ∧ 0 < k ∧ v = u + 5^(j-1)*r ∧
      ((5:ℕ).digits u).length + k = j-1 ∧
      (5:ℕ).digits v = (5:ℕ).digits u ++ List.replicate k 0 ++ (5:ℕ).digits r := by
  intro j
  have hlu : u < j := (Nat.lt_digits_length_iff (by decide) _).mpr (Runs.size u)
  have hl := (Nat.digits_length_le_iff (by decide) _).mpr (Runs.gap hu)
  have h₁ : 10^(j-1) ≤ 2^(1+4*u) :=
    (Nat.lt_digits_length_iff (by decide) _).mp (by change j-1 < j; omega)
  have h₂ : 10^(j-1) ≤ 2^(1+4*v) :=
    h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := (Questions.match_length (by omega) hx h₁).symm.trans
    (Questions.match_length (by omega) hy h₂)
  rw [show (1+4*u)/4 = u by omega,show (1+4*v)/4 = v by omega,
    ZMod.natCast_eq_natCast_iff] at hc
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hv.le).mp hc
  have hp : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega,mul_zero] at hr
    omega
  let k := j-1 - ((5:ℕ).digits u).length
  have hk : ((5:ℕ).digits u).length+k = j-1 := by unfold k; omega
  refine ⟨r,k,hp,by unfold k; omega,by omega,hk,?_⟩
  rw [Nat.digits_append_zeroes_append_digits (by decide) hp,hk,
    show u + 5^(j-1)*r = v by omega]

theorem runs_pos (hu : 0 < u) : 0 < runs u := by
  obtain ⟨i,d,t,hd,hd',he,_⟩ := Search.split_weight u hu
  rw [runs,Set.ncard_pos (Runs.finite_starts _)]
  refine ⟨i,?_,?_⟩
  · rw [he,Nat.mul_div_cancel_left _ (by positivity)]
    omega
  by_cases hi : i = 0
  · exact .inl hi
  refine .inr ?_
  have hi' : i = i-1+1 := by omega
  conv_lhs =>
    lhs
    lhs
    rw [he]
    arg 1
    rw [hi',pow_succ]
  rw [mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
  omega

theorem runs_strict (hu : oneTwo (2^(1+4*u))) (hv : oneTwo (2^(1+4*v))) (hle : u < v) :
    runs u < runs v := by
  by_cases h : 2 ≤ u
  · exact Runs.more h hle (Runs.same_low hle.le hu hv)
  rcases (by omega : u = 0 ∨ u = 1) with rfl|rfl
  · have he : runStarts 0 = ∅ := by ext; simp [runStarts]
    simpa [runs,he] using runs_pos hle
  have hh := hu 1 (by decide)
  exfalso
  revert hh
  decide +kernel

/-- At most one solution for each possible run count, including zero. -/
theorem runs_exact (H : ℕ) :
    let A := {u : ℕ | (∀ d ∈ (10:ℕ).digits (2^(1+4*u)), d = 1 ∨ d = 2) ∧
      runCount ((5:ℕ).digits u) ≤ H}
    A.Finite ∧ A.ncard ≤ H+1 := by
  simp only [← one_two_iff,runCount_eq]
  let A := {u : ℕ | oneTwo (2^(1+4*u)) ∧ runs u ≤ H}
  have hi : Set.InjOn runs A := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h|h|h
    · exact False.elim ((runs_strict hu.1 hv.1 h).ne he)
    · exact h
    · exact False.elim ((runs_strict hv.1 hu.1 h).ne he.symm)
  refine ⟨bounded_runs H,?_⟩
  rw [← hi.ncard_image]
  have hs : runs '' A ⊆ (range (H+1) : Set ℕ) := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_range.mpr (Nat.lt_succ_of_le hu.2)
  simpa only [Set.ncard_coe_finset,card_range] using Set.ncard_le_ncard hs

end
end EvenPowerDigits.Statements
