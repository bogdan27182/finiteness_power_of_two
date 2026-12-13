import EvenPowerDigits.Explicit.Rows

namespace EvenPowerDigits.Explicit

noncomputable section

open Finset
open scoped Pointwise Classical

/-!
Specification of both loops in the depth-thirty calculation. The two
arrays in the implementation are allowed to contain unused entries.
Every used output entry depends solely on the previous input array.
-/

abbrev Buffers := Array ℕ × Array ℕ

def fill (n : ℕ) (f : ℕ → ℕ) (w : Array ℕ) :=
  (List.range' 0 n).foldl (fun v i => v.setIfInBounds i (f i)) w

theorem fill_succ (n : ℕ) (f : ℕ → ℕ) (w : Array ℕ) :
    fill (n+1) f w = (fill n f w).setIfInBounds n (f n) := by
  simp [fill,List.range'_1_concat]

theorem fill_size (n : ℕ) (f : ℕ → ℕ) (w : Array ℕ) : (fill n f w).size = w.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill_succ,Array.size_setIfInBounds,ih]

theorem fill_get {n i : ℕ} (f : ℕ → ℕ) (w : Array ℕ) (hn : n ≤ w.size) (hi : i < n) :
    entry (fill n f w) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hj : i < (fill n f w).size := by rw [fill_size]; omega
    rw [fill_succ,entry,dif_pos (by rwa [Array.size_setIfInBounds]),
      Array.getElem_setIfInBounds hj]
    by_cases h : n = i
    · simp [h]
    rw [if_neg h]
    simpa only [entry,dif_pos hj] using ih (by omega) (by omega)

def grow (t j : ℕ) : Buffers :=
  (List.range' 0 j).foldl (fun B k =>
    (fill (2*2^k) (fun u => 2 * row B.1 (2^k) (inverse (2^k)) u / 5) B.2,B.1))
    ((Array.replicate (2^t) 0).setIfInBounds 0 (2^48),Array.replicate (2^t) 1)

def update (t h : ℕ) : Buffers :=
  (List.range' 0 h).foldl (fun B _ =>
    (fill (2^t) (fun u => 2 * max (row B.1 (2^t) (inverse (2^t)) u)
      (row B.1 (2^t) (inverse (2^t)) (u+2^t)) / 5) B.2,B.1)) (grow t t)

theorem grow_succ (t j : ℕ) :
    grow t (j+1) = (fill (2*2^j) (fun u =>
      2 * row (grow t j).1 (2^j) (inverse (2^j)) u / 5) (grow t j).2,(grow t j).1) := by
  simp [grow,List.range'_1_concat]

theorem update_succ (t h : ℕ) :
    update t (h+1) = (fill (2^t) (fun u =>
      2 * max (row (update t h).1 (2^t) (inverse (2^t)) u)
        (row (update t h).1 (2^t) (inverse (2^t)) (u+2^t)) / 5)
          (update t h).2,(update t h).1) := by
  simp [update,List.range'_1_concat]

theorem vector_eq (t h : ℕ) : vector t h = (update t h).1 := by
  simp [vector,update,grow,fill]

theorem grow_size (t j : ℕ) :
    (grow t j).1.size = 2^t ∧ (grow t j).2.size = 2^t := by
  induction j with
  | zero => simp [grow]
  | succ j ih => rw [grow_succ]; simp only [fill_size,ih,true_and]

theorem update_size (t h : ℕ) :
    (update t h).1.size = 2^t ∧ (update t h).2.size = 2^t := by
  induction h with
  | zero => exact grow_size t t
  | succ h ih => rw [update_succ]; simp only [fill_size,ih,true_and]

theorem initial_entry (t : ℕ) : entry (grow t 0).1 0 = 2^48 := by
  have hp : 0 < (Array.replicate (2^t) (0:ℕ)).size := by simp
  change entry ((Array.replicate (2^t) 0).setIfInBounds 0 (2^48)) 0 = _
  rw [entry,dif_pos (by rwa [Array.size_setIfInBounds]),Array.getElem_setIfInBounds hp,if_pos rfl]

theorem grow_entry {t j u : ℕ} (hj : j < t) (hu : u < 2^(j+1)) :
    entry (grow t (j+1)).1 u = 2 * row (grow t j).1 (2^j) (inverse (2^j)) u / 5 := by
  rw [grow_succ]
  refine fill_get _ _ ?_ (by rwa [← pow_succ'])
  rw [(grow_size t j).2,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hj

theorem vector_entry {t u : ℕ} (h : ℕ) (hu : u < 2^t) :
    entry (vector t (h+1)) u = 2 * max (row (vector t h) (2^t) (inverse (2^t)) u)
      (row (vector t h) (2^t) (inverse (2^t)) (u+2^t)) / 5 := by
  rw [vector_eq,vector_eq,update_succ]
  exact fill_get _ _ (update_size t h).2.ge hu

theorem scale_floor (x : ℕ) : (2*x/5:ℕ) = ⌊(2*(x:ℝ))/5⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
  constructor <;> norm_cast <;> omega

end
end EvenPowerDigits.Explicit
