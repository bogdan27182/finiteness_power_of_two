import EvenPowerDigits.Questions.Periodic
import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List

/-! Infinite sequences and arbitrary Mathlib regular languages, both
read starting at the units digit. -/

namespace EvenPowerDigits.Questions

def segment (s : ℕ → Fin 5) (j r : ℕ) : Digits :=
  List.ofFn fun i : Fin r => s (j+i.val)

@[simp] theorem segment_length (s : ℕ → Fin 5) (j r : ℕ) :
    (segment s j r).length = r := List.length_ofFn

theorem segment_append (s : ℕ → Fin 5) (j r t : ℕ) :
    segment s j (r+t) = segment s j r ++ segment s (j+r) t := by
  simp [segment,List.ofFn_add,add_assoc]

def Path (s : ℕ → Fin 5) : Prop := ∀ n : ℕ, 0 < n → good (segment s 0 n)

theorem periodic_segment {s : ℕ → Fin 5} {j r : ℕ} (h : ∀ i ≥ j, s (i+r) = s i)
    (k : ℕ) : segment s j (k*r) = copies (segment s j r) k := by
  induction k with
  | zero => simp [segment,copies]
  | succ k ih =>
    rw [Nat.succ_mul,add_comm,segment_append,copies_succ,← ih]
    congr 1
    unfold segment
    congr 1
    funext i
    rw [add_right_comm, h _ (by omega)]

/-- No infinite admissible path is eventually periodic. -/
theorem not_periodic {s : ℕ → Fin 5} (hs : Path s) :
    ¬ ∃ j r : ℕ, 0 < r ∧ ∀ i ≥ j, s (i+r) = s i := by
  rintro ⟨j,r,hr,h⟩
  apply no_pumping (a := segment s 0 (j+1)) (b := segment s (j+1) r)
    (by simp [← List.length_pos_iff]) (by simpa [← List.length_pos_iff])
  intro k
  have he := hs ((j+1)+k*r) (by omega)
  rw [segment_append,zero_add,periodic_segment (fun i (hi : j+1 ≤ i) => h i (by omega))] at he
  exact he

theorem pumped_contradiction {a b c : Digits} (hb : b ≠ [])
    (h : ∀ k, good (a ++ copies b k ++ c)) : False := by
  have ha : a ++ b ≠ [] := by simp [hb]
  apply no_pumping ha hb
  intro k
  have hh := h (k+1)
  rw [copies_succ,← List.append_assoc] at hh
  exact good_prefix (by simp [hb]) hh

/-- Each word of a DFA language contained in the admissible endings
has length strictly smaller than the number of states. -/
theorem dfa_bound {σ : Type} [Fintype σ] (M : DFA (Fin 5) σ)
    (h : ∀ w ∈ M.accepts, good w) (w : Digits) (hw : w ∈ M.accepts) :
    w.length < Fintype.card σ := by
  by_contra! hlen
  obtain ⟨a,b,c,_,_,hb,hloop⟩ := M.pumping_lemma hw hlen
  refine pumped_contradiction (a := a) (c := c) hb (fun k => h _ (hloop ?_))
  refine Language.mem_mul.mpr ⟨a ++ copies b k,?_,c,rfl,rfl⟩
  refine Language.mem_mul.mpr ⟨a,rfl,copies b k,?_,rfl⟩
  exact Language.mem_kstar.mpr ⟨List.replicate k b,rfl,fun _ hy =>
    (List.mem_replicate.mp hy).2⟩

theorem regular_finite (L : Language (Fin 5)) (hL : L.IsRegular)
    (h : ∀ w ∈ L, good w) : Set.Finite {w : Digits | w ∈ L} := by
  obtain ⟨σ,inst,M,rfl⟩ := hL
  exact (List.finite_length_lt (Fin 5) (Fintype.card σ)).subset (fun w hw => dfa_bound M h w hw)

end EvenPowerDigits.Questions
