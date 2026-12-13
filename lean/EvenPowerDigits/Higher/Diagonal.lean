import EvenPowerDigits.Higher.Frequencies

/-! Exact diagonal terms of the second and fourth moments. -/

namespace EvenPowerDigits.Higher

open Finset
open scoped Classical

variable {h : ℕ}

theorem diagonal_fibers (r h : ℕ) :
    (diagonal r h).card =
      ∑ x : Tuple r h, (univ.filter fun y : Tuple r h => Same (x,y)).card := by
  have he := Fintype.sum_prod_type (fun p : Pair r h => if Same p then 1 else (0:ℕ))
  simpa only [diagonal,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using he

theorem single (x y : Tuple 1 h) : Same (x,y) ↔ x = y := by
  constructor
  · intro h
    have hh := h (x 0)
    by_contra hn
    have he : y 0 ≠ x 0 := fun he => hn (funext fun i => by fin_cases i; exact he.symm)
    simp [occurrences,he,filter_singleton] at hh
  rintro rfl
  exact fun _ => rfl

theorem diagonal_one (h : ℕ) : (diagonal 1 h).card = h := by
  rw [diagonal_fibers]
  have hs (x : Tuple 1 h) : (univ.filter fun y : Tuple 1 h => Same (x,y)) = {x} := by
    ext y
    simp [single,eq_comm]
  simp [hs]

theorem d_one (h : ℕ) : d 1 h = 1/(h:ℝ) := by
  rw [d,diagonal_one]
  by_cases hh : h = 0
  · simp [hh]
  norm_num
  field_simp

def swap (x : Tuple 2 h) : Tuple 2 h := ![x 1,x 0]

theorem occurrences_two (x : Tuple 2 h) (i : Fin h) :
    occurrences x i = (if x 0 = i then 1 else 0) + (if x 1 = i then 1 else 0) := by
  have he := sum_boole (R := ℕ) (fun j => x j = i) univ
  simp only [Nat.cast_id,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  exact he.symm

theorem same_two (x y : Tuple 2 h) : Same (x,y) ↔ y = x ∨ y = swap x := by
  constructor
  · intro h
    have h₀ := h (x 0)
    have h₁ := h (x 1)
    simp only [occurrences_two,if_true] at h₀ h₁
    have e₀ : y 0 = x 0 ∧ y 1 = x 1 ∨ y 0 = x 1 ∧ y 1 = x 0 := by
      by_cases he : x 0 = x 1
      · rw [he] at h₀ ⊢
        simp only [if_true] at h₀
        split_ifs at h₀ <;> omega
      simp only [if_neg he,if_neg (Ne.symm he)] at h₀ h₁
      split_ifs at h₀ h₁ <;> omega
    rcases e₀ with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact .inl (funext fun i => by fin_cases i <;> assumption)
    exact .inr (funext fun i => by fin_cases i <;> assumption)
  rintro (rfl|rfl) i
  · rfl
  rw [occurrences_two,occurrences_two]
  exact add_comm _ _

theorem swap_eq (x : Tuple 2 h) : swap x = x ↔ x 0 = x 1 := by
  constructor
  · intro he
    exact congrFun he 1
  intro he
  funext i
  fin_cases i <;> simp [swap,he]

theorem diagonal_two (h : ℕ) : (diagonal 2 h).card + h = 2*h^2 := by
  let T := univ.filter (fun x : Tuple 2 h => x 0 = x 1)
  have hc : T.card = h := by
    have he : T = univ.image (fun i : Fin h => fun _ : Fin 2 => i) := by
      ext x
      simp only [T,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro hx
        refine ⟨x 0,?_⟩
        funext i
        fin_cases i <;> simp [hx]
      rintro ⟨i,rfl⟩
      rfl
    rw [he,card_image_of_injective _ (fun i j he => congrFun he 0),card_univ,Fintype.card_fin]
  have hs : ∑ x : Tuple 2 h, (if x 0 = x 1 then 1 else (0:ℕ)) = h := by
    simpa [T] using (sum_boole (R := ℕ) (fun x : Tuple 2 h => x 0 = x 1) univ).trans hc
  rw [diagonal_fibers]
  calc
    _ = ∑ x : Tuple 2 h, ((univ.filter fun y : Tuple 2 h => Same (x,y)).card +
        (if x 0 = x 1 then 1 else (0:ℕ))) := by rw [sum_add_distrib,hs]
    _ = ∑ _x : Tuple 2 h, 2 := by
      apply sum_congr rfl
      intro x _
      have he : (univ.filter fun y : Tuple 2 h => Same (x,y)) = {x,swap x} := by
        ext y
        simp only [mem_filter,mem_univ,true_and,same_two,mem_insert,mem_singleton]
      rw [he]
      split
      · rename_i h
        rw [(swap_eq x).mpr h]
        simp
      · rename_i h
        have hne := mt (swap_eq x).mp h
        simp [Ne.symm hne]
    _ = _ := by simp [Nat.mul_comm]

theorem d_two (h : ℕ) : d 2 h = (2*(h:ℝ)^2-h)/(h:ℝ)^4 := by
  have he : ((diagonal 2 h).card:ℝ) + h = 2*(h:ℝ)^2 := by exact_mod_cast diagonal_two h
  rw [d,eq_sub_of_add_eq he]

end EvenPowerDigits.Higher
