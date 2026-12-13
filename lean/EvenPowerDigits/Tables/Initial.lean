import EvenPowerDigits.Attained

/-! Initial counts, obtained directly from the word recurrence and
the two possible units digits. No compiled computations are needed. -/

namespace EvenPowerDigits.Search

open Finset Lift Explicit

def rawF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, u =>
    let n := 2^j
    let i := u/2 + 2*n
    let b := inverse n
    rawF j (i*b % n) + rawF j ((i-1)*b % n) +
      if u%2 = 0 then rawF j ((i-2)*b % n) else 0

theorem rawF_entry (j u : ℕ) (hu : u < 2^j) : rawF j u = entry (counts j) u := by
  induction j generalizing u with
  | zero =>
    simp at hu
    subst u
    rfl
  | succ j ih =>
    rw [counts,entry,dif_pos (by simpa [pow_succ'] using hu),Array.getElem_ofFn]
    simp only [rawF,row,ih _ (Nat.mod_lt _ (by positivity))]

theorem rawF_eq (j : ℕ) (u : ℤ) : (rawF j (res j u) : ℤ) = f j u := by
  rw [rawF_entry _ _ (res_lt _ _)]
  have he := (counts_eq j u).symm
  unfold weight at he
  exact_mod_cast he

def atLevel (j : ℕ) :=
  rawF j (res j (negFifth j 1)) + rawF j (res j (negFifth j 2))

theorem atLevel_spec {j N : ℕ} (hN : period (j+1) ≤ N+1) :
    (nodes N (j+1)).card = atLevel j := by
  rw [nodes_eq_attained (Nat.succ_pos _) hN,← tested_eq_attained]
  apply Nat.cast_injective (R := ℤ)
  rw [actual_end,atLevel,Nat.cast_add,rawF_eq,rawF_eq]

theorem first_twelve {N : ℕ} (hN : 10^15 ≤ N) :
    (List.range 12).map (fun i => (nodes N (i+1)).card) =
      [2,5,12,30,74,185,462,1156,2889,7221,18056,45139] := by
  have he : (List.range 12).map (fun i => (nodes N (i+1)).card) =
      (List.range 12).map atLevel := by
    refine List.map_congr_left fun i hi => atLevel_spec ?_
    have hj : i+1 ≤ 12 := List.mem_range.mp hi
    exact (Nat.le_of_dvd (P_pos _) (P_mono hj)).trans
      ((by decide : period 12 ≤ 10^15).trans (hN.trans (Nat.le_succ N)))
  rw [he]
  decide +kernel

end EvenPowerDigits.Search
