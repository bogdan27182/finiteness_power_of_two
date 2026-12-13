import EvenPowerDigits.Tables.Histogram
import WeightCore

/-! States of the weight-limited traversal. At level j a state is just a
surviving class with weight at most twelve. A new partial exponent occurs
at a root, or when the highest digit just read is nonzero. -/

namespace EvenPowerDigits.Search.Table

open Finset Lift
open scoped Classical

variable {N j k e z d h w ℓ : ℕ} {b : Bool}

theorem weight_split (x i : ℕ) :
    weightFive x = weightFive (x%5^i) + weightFive (x/5^i) := by
  induction i generalizing x with
  | zero => simp [Nat.mod_one,weightFive]
  | succ i ih =>
    rw [weightFive_step x,weightFive_step (x%5^(i+1)),pow_succ',
      Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      ← Nat.div_div_eq_div_mul,ih (x/5)]
    omega

theorem weight_child (he : e < period j) (hd : d < 5) :
    weightFive ((e+period j*d)/4) = weightFive (e/4) + if d = 0 then 0 else 1 := by
  have he' : e/4 < 5^(j-1) := by
    rw [Nat.div_lt_iff_lt_mul (by decide),mul_comm]
    exact he
  rw [period,mul_assoc,Nat.add_mul_div_left _ _ (by decide),
    weight_split _ (j-1),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he',
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt he',zero_add,
    weightFive_step d,Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hd]
  simp [weightFive]

theorem weight_parent (j z : ℕ) : weightFive (z%period j/4) ≤ weightFive (z/4) := by
  rw [period,Nat.mod_mul_right_div_self]
  exact (weight_split (z/4) (j-1)).symm ▸ Nat.le_add_right _ _

def fresh (j e : ℕ) : Prop := j = 1 ∨ period (j-1) ≤ e

theorem fresh_child (hj : 0 < j) (he : e < period j) (d : ℕ) :
    fresh (j+1) (e + period j*d) ↔ d ≠ 0 := by
  rw [fresh,Nat.add_sub_cancel]
  by_cases hd : d = 0
  · subst d
    simp [hj.ne',he.not_ge]
  have := Nat.le_mul_of_pos_right (period j) (Nat.pos_of_ne_zero hd)
  omega

def keep (ℓ w : ℕ) (b : Bool) (z : ℕ) : Prop :=
  weightFive (z/4) = w ∧ (b = true → fresh ℓ z)

abbrev ceiling := period 80

noncomputable def states (ℓ w : ℕ) (b : Bool) :=
  (nodes ceiling ℓ).filter (keep ℓ w b)

noncomputable def freq (ℓ w : ℕ) (b : Bool) := (states ℓ w b).card

noncomputable def part (ℓ w : ℕ) (b : Bool) (j e : ℕ) :=
  ((descendants ceiling ℓ j e).filter (keep ℓ w b)).card

theorem part_empty (h : tally ceiling ℓ j e = 0) : part ℓ w b j e = 0 :=
  Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans h.le)

theorem part_over (h : w < weightFive (e/4)) : part ℓ w b j e = 0 := by
  rw [part,card_eq_zero,filter_eq_empty_iff]
  intro z hz hk
  obtain ⟨_,_,rfl⟩ := mem_descendants.mp hz
  exact h.not_ge ((weight_parent _ _).trans hk.1.le)

theorem part_here (he : Node ceiling j e) (w : ℕ) (b : Bool) :
    part j w b j e = if keep j w b e then 1 else 0 := by
  have h : descendants ceiling j j e = {e} := by
    ext z
    rw [mem_descendants,mem_singleton]
    constructor
    · rintro ⟨hz,_,hh⟩
      rwa [Nat.mod_eq_of_lt hz.range] at hh
    rintro rfl
    exact ⟨he,le_rfl,Nat.mod_eq_of_lt he.range⟩
  rw [part,h,filter_singleton]
  split <;> simp

theorem part_stop (he : Node ceiling j e) (hl : ℓ ≤ j) :
    part ℓ w b j e = if j = ℓ ∧ keep ℓ w b e then 1 else 0 := by
  rcases hl.eq_or_lt with rfl|h
  · simp only [part_here he,true_and]
  rw [part_empty (tally_early h _ _),if_neg (fun h' => h.ne' h'.1)]

theorem part_split (he : Node ceiling j e) (hj : 0 < j) :
    part ℓ w b j e = (if j = ℓ ∧ keep ℓ w b e then 1 else 0) +
      ∑ d ∈ range 5, part ℓ w b (j+1) (e + period j*d) := by
  rcases le_or_gt ℓ j with h|h
  · rw [sum_eq_zero (fun d _ => part_empty (tally_early (Nat.lt_succ_of_le h) _ _)),
      add_zero,part_stop he h]
  rw [if_neg (fun h' => h.ne h'.1),zero_add,part,he.descend hj h,
    filter_biUnion,card_biUnion]
  · rfl
  intro d _ d' _ hn
  apply disjoint_left.mpr
  intro z hz hz'
  have h₁ := (mem_descendants.mp (mem_filter.mp hz).1).2.2
  have h₂ := (mem_descendants.mp (mem_filter.mp hz').1).2.2
  exact hn (Nat.eq_of_mul_eq_mul_left (P_pos _) (Nat.add_left_cancel (h₁.symm.trans h₂)))

theorem freq_eq (hl : 0 < ℓ) (w : ℕ) (b : Bool) :
    freq ℓ w b = part ℓ w b 1 1 + part ℓ w b 1 2 := by
  have he : nodes ceiling ℓ = descendants ceiling ℓ 1 1 ∪ descendants ceiling ℓ 1 2 := by
    ext z
    rw [mem_nodes,mem_union,mem_descendants,mem_descendants]
    constructor
    · intro hz
      rcases (hz.parent (by decide : 0 < 1) hl).first with h|h
      · exact .inl ⟨hz,hl,h⟩
      exact .inr ⟨hz,hl,h⟩
    exact fun h => h.elim And.left And.left
  rw [freq,states,he,filter_union,card_union_of_disjoint]
  · rfl
  apply disjoint_left.mpr
  intro z h₁ h₂
  exact absurd ((mem_descendants.mp (mem_filter.mp h₁).1).2.2.symm.trans
    (mem_descendants.mp (mem_filter.mp h₂).1).2.2) (by decide)

end EvenPowerDigits.Search.Table
