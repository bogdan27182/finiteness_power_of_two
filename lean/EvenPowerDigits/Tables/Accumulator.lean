import TableCore
import EvenPowerDigits.Tables.Nodes

/-! A per-coordinate specification, shared by the sequential and parallel counts. -/

namespace EvenPowerDigits.Search.Table

open Finset Lift

variable {ℓ n m j e N : ℕ} {f g : Array ℕ → Array ℕ}

def Accum (ℓ : ℕ) (f : Array ℕ → Array ℕ) (n : ℕ) :=
  ∀ (v : Array ℕ) (c : ℕ), v[ℓ]? = some c → (f v)[ℓ]? = some (c+n)

theorem Accum.then_do (hf : Accum ℓ f n) (hg : Accum ℓ g m) :
    Accum ℓ (fun v => g (f v)) (n+m) := by
  intro v c hc
  rw [← add_assoc]
  exact hg _ _ (hf v c hc)

theorem Accum.same (ℓ : ℕ) : Accum ℓ (fun v => v) 0 :=
  fun _ _ h => h

theorem bump_spec (ℓ j : ℕ) : Accum ℓ (bump j) (if j = ℓ then 1 else 0) := by
  intro v c hc
  simp only [bump,Array.getElem?_modify,hc]
  split <;> rfl

theorem each_spec {s : ℕ → ℕ} {F : ℕ → Array ℕ → Array ℕ}
    (h : ∀ d < 5, Accum ℓ (F d) (s d)) :
    Accum ℓ (each F) (∑ d ∈ range 5, s d) := by
  simp only [sum_range_succ,sum_range_zero,zero_add]
  exact ((((h 0 (by decide)).then_do (h 1 (by decide))).then_do
    (h 2 (by decide))).then_do (h 3 (by decide))).then_do (h 4 (by decide))

def Jobs (ℓ : ℕ) (L : List Job) (n : ℕ) :=
  Accum ℓ (fun v => L.foldl (fun w t => merge w t.get) v) n

theorem Jobs.append {L L' : List Job} (h : Jobs ℓ L n) (h' : Jobs ℓ L' m) :
    Jobs ℓ (L ++ L') (n+m) := by
  simp only [Jobs,List.foldl_append]
  exact Accum.then_do h h'

theorem Jobs.nil (ℓ : ℕ) : Jobs ℓ [] 0 := Accum.same _

theorem Jobs.single {t : Job} (ht : t.get[ℓ]? = some n) :
    Jobs ℓ [t] n := by
  intro v c hc
  simp [merge,Array.getElem?_zipWith,hc,ht]

theorem Jobs.branches {s : ℕ → ℕ} {F : ℕ → List Job} {b : ℕ}
    (h : ∀ d < b, Jobs ℓ (F d) (s d)) :
    Jobs ℓ ((List.range b).flatMap F) (∑ d ∈ range b, s d) := by
  induction b with
  | zero => exact Jobs.nil _
  | succ b ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,sum_range_succ]
    exact (ih (fun d hd => h d (by omega))).append (h b (by omega))

theorem blank_spec (hl : ℓ ≤ 80) : blank[ℓ]? = some 0 := by
  simp [blank,show ℓ < 81 by omega]

theorem Accum.start (h : Accum ℓ f n) (hl : ℓ ≤ 80) : (f blank)[ℓ]? = some n := by
  simpa only [zero_add] using h blank 0 (blank_spec hl)

theorem Jobs.start {L : List Job} (h : Jobs ℓ L n) (hl : ℓ ≤ 80) :
    (collect L)[ℓ]? = some n := Accum.start h hl

theorem one_split (he : Node N j e) (hj : 0 < j) (hN : N < e+period j) (ℓ : ℕ) :
    tally N ℓ j e = (if j = ℓ then 1 else 0) + tally N ℓ (j+1) e := by
  rw [he.split hj,sum_eq_single_of_mem 0 (mem_range.mpr (by decide)),mul_zero,add_zero]
  intro d _ hd
  apply tally_invalid (Nat.succ_pos _)
  intro h
  have := Nat.le_mul_of_pos_right (period j) (Nat.pos_of_ne_zero hd)
  have := h.cap
  omega

theorem stop (he : Node N j e) (hl : ℓ ≤ j) :
    tally N ℓ j e = if j = ℓ then 1 else 0 := by
  rcases hl.eq_or_lt with rfl|h
  · rw [he.tally_self,if_pos rfl]
  rw [tally_early h,if_neg h.ne']

theorem stay_iff (he : Node N j e) (hj : 0 < j) :
    Node N (j+1) e ↔ digit (R (j+1) e) j < 5 := by
  simpa [he.cap] using he.lift hj (show 0 < 5 by decide)

theorem full_digit (hj : j < 80) (e : ℕ) :
    digit (R (j+1) e) j = R 80 e / 10^j % 10 :=
  digit_R hj (Nat.mod_modEq _ _)

theorem trail_spec {k : ℕ} (hj : 0 < j) (hs : j+k = 80) (hl : ℓ ≤ 80)
    (he : Node N j e) (hN : N < e + period j) :
    Accum ℓ (trail k (R 80 e / 10^j)) (tally N ℓ j e) := by
  induction k generalizing j with
  | zero =>
    simp only [add_zero] at hs
    subst j
    rw [stop he hl]
    exact bump_spec _ _
  | succ k ih =>
    rw [one_split he hj hN]
    have h : N < e + period (j+1) := by
      rw [P_next hj]
      omega
    by_cases hchild : Node N (j+1) e
    · have htest := (stay_iff he hj).mp hchild
      rw [full_digit (by omega)] at htest
      have hc := ih (by omega) (by omega) hchild h
      rw [pow_succ,← Nat.div_div_eq_div_mul] at hc
      simpa only [trail,if_pos htest,show 80-(k+1)=j by omega] using
        (bump_spec ℓ j).then_do hc
    have htest := mt (stay_iff he hj).mpr hchild
    rw [full_digit (by omega)] at htest
    simp only [trail,if_neg htest,tally_invalid (Nat.succ_pos _) hchild,add_zero,
      show 80-(k+1)=j by omega]
    exact bump_spec _ _

end EvenPowerDigits.Search.Table
