import EvenPowerDigits.Tables.Histogram

/-! From the histogram to the figures in Section 8. The four named witnesses
are evaluated by kernel reduction independently of the large traversals. -/

namespace EvenPowerDigits.Search.Table

open Finset Lift

variable {N k n j m c d : ℕ} {v : Array ℕ}

noncomputable def total (N : ℕ) := ∑ i ∈ range 81, count N i

def entry (v : Array ℕ) (i : ℕ) := v[i]?.getD 0

def entries (v : Array ℕ) := ((List.range 81).map (entry v)).sum

theorem count_eq (h₀ : 2 ≤ N) (hN : N ≤ 10^21) (hv : histogram N = v) (hj : j ≤ 80) :
    count N j = entry v j := by
  rw [entry,← hv,histogram_spec h₀ hN hj]
  rfl

theorem total_eq (h₀ : 2 ≤ N) (hN : N ≤ 10^21) (hv : histogram N = v) :
    total N = entries v := by
  have he : total N = ∑ i ∈ range 81, entry v i := by
    refine sum_congr rfl fun i hi => count_eq h₀ hN hv ?_
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  rw [he,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

/-- All mathematical columns of a row and the first rejected digit. -/
structure Row (N n j c m d : ℕ) : Prop where
  size : total N = n
  subtrees : count N 11 = 18056
  last : count N j = c
  positive : 0 < c
  later : ∀ i, j < i → i ≤ 80 → count N i = 0
  witness : Node N j m
  next_digit : digit (2^m) j = d

theorem row (h₀ : 2 ≤ N) (hN : N ≤ 10^21) (hv : histogram N = v) (hj : j ≤ 80)
    (ht : entries v = n) (hb : entry v 11 = 18056)
    (hc : entry v j = c) (hpos : 0 < c)
    (hl : ∀ i : Fin 81, j < i.val → entry v i = 0)
    (hw : Node N j m ∧ digit (2^m) j = d) : Row N n j c m d := by
  refine ⟨(total_eq h₀ hN hv).trans ht,(count_eq h₀ hN hv (by decide)).trans hb,
    (count_eq h₀ hN hv hj).trans hc,hpos,?_,hw.1,hw.2⟩
  intro i hi hi'
  rw [count_eq h₀ hN hv hi']
  exact hl ⟨i,by omega⟩ hi

/-- A direct calculation modulo 10^80, valid for exponents at least j. -/
theorem witness (hj : 0 < j) (hj' : j < 80) (hm : j ≤ m) (hm' : m < 2^70)
    (hp : m < period j) (hN : m ≤ N)
    (hw : bad j (power 2 70 m) = false ∧ digit (power 2 70 m) j = d) :
    Node N j m ∧ digit (2^m) j = d := by
  have h := power_congr 2 70 m hm'
  have hl := h.of_dvd (show 10^j ∣ modulus from pow_dvd_pow _ hj'.le)
  have he : power 2 70 m % 10^j = R j m :=
    Eq.trans hl (R_of_congr hj hm (Nat.ModEq.refl _))
  refine ⟨⟨hp,hN,(bad_iff.mp hw.1).congr ?_⟩,?_⟩
  · rw [← he]
    exact (Nat.mod_modEq _ _).symm
  have hd := h.of_dvd (show 10^j*10 ∣ modulus by
    rw [← pow_succ]; exact pow_dvd_pow _ hj')
  rw [← hw.2,digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
    show power 2 70 m % (10^j*10) = 2^m % (10^j*10) from hd]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem sample15 : Node (10^15) 51 243083206322090 ∧
    digit (2^243083206322090) 51 = 8 := by
  apply witness <;> decide +kernel

theorem sample18 : Node (10^18) 62 292238183722566222 ∧
    digit (2^292238183722566222) 62 = 9 := by
  apply witness <;> decide +kernel

theorem sample20 : Node (10^20) 66 34045425996412954649 ∧
    digit (2^34045425996412954649) 66 = 7 := by
  apply witness <;> decide +kernel

theorem sample21 : Node (10^21) 70 204202333085976046065 ∧
    digit (2^204202333085976046065) 70 = 9 := by
  apply witness <;> decide +kernel

end EvenPowerDigits.Search.Table
