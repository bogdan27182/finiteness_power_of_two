import EvenPowerDigits.Tables.Initial
import EvenPowerDigits.Effective.Extrema
import EvenPowerDigits.Tables.Histogram

namespace EvenPowerDigits.Search


open Explicit Effective Certificate Lift

/-! Initial levels where the cutoff contains a complete period. The
word recurrence and the depth-19 array give an independent check of
these counts even for the largest search. -/

variable {t u j N : ℕ}

theorem early_vector (ht : t ≤ 19) (hu : u < 2^t) :
    rawF t u = packed t u := by
  rw [rawF_entry _ _ hu]
  refine packed_correct ?_ _ hu
  intro j hj
  have hj' : j < 19 := hj.trans_le ht
  interval_cases j
  · exact level0
  · exact level1
  · exact level2
  · exact level3
  · exact level4
  · exact level5
  · exact level6
  · exact level7
  · exact level8
  · exact level9
  · exact level10
  · exact level11
  · exact level12
  · exact level13
  · exact level14
  · exact level15
  · exact level16
  · exact level17
  · exact level18


noncomputable def accelerated : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | t+1 => if t < 19 then packed (t+1) else
    update (accelerated t) (2^t) (inverse (2^t))

theorem accelerated_eq (hu : u < 2^t) : accelerated t u = rawF t u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    rw [accelerated]
    split
    next ht => exact (early_vector ht hu).symm
    rw [rawF]
    simp only [update,ih (Nat.mod_lt _ (by positivity : 0 < 2^t))]

noncomputable def initialCount (j : ℕ) :=
  accelerated j (res j (negFifth j 1)) + accelerated j (res j (negFifth j 2))

theorem initialCount_spec (hn : period (j+1) ≤ N+1) :
    Table.count N (j+1) = initialCount j := by
  rw [Table.count,if_neg (Nat.succ_ne_zero _),atLevel_spec hn,atLevel,initialCount,
    accelerated_eq (res_lt _ _),accelerated_eq (res_lt _ _)]

def firstLevels : Array ℕ := #[
  1, 2, 5, 12, 30, 74, 185,
  462, 1156, 2889, 7221, 18056, 45139, 112846,
  282111, 705272, 1763141, 4407823, 11019588, 27549134, 68872849,
  172181929, 430454788, 1076137016, 2690342701, 6725856430, 16814640509, 42036601707,
  105091505043, 262728761396, 656821899155]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem initialCount_value (j : ℕ) (hj : j < 30) :
    initialCount j = firstLevels.getD (j+1) 0 := by
  interval_cases j <;> decide +kernel

theorem before_cutoff (hn : period j ≤ N+1) (hj : j ≤ 30) :
    Table.count N j = firstLevels.getD j 0 := by
  cases j with
  | zero => rfl
  | succ j => exact (initialCount_spec hn).trans (initialCount_value _ hj)

theorem initial_thirty (j : ℕ) (hj : j ≤ 30) :
    Table.count (10^21) j = firstLevels.getD j 0 :=
  before_cutoff ((Nat.le_of_dvd (P_pos _) (P_mono hj)).trans
    (by decide : period 30 ≤ 10^21+1)) hj

theorem initial_twenty_eight (j : ℕ) (hj : j ≤ 28) :
    Table.count (10^20) j = firstLevels.getD j 0 :=
  before_cutoff ((Nat.le_of_dvd (P_pos _) (P_mono hj)).trans
    (by decide : period 28 ≤ 10^20+1)) (by omega)

end EvenPowerDigits.Search
