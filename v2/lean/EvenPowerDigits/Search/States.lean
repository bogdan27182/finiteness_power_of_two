import EvenPowerDigits.Search.AnyWeight

namespace EvenPowerDigits.Search.AnyWeight


open Finset Lift Table

/-!
The partial states of the search in Section 7, without a depth cutoff.
The weight already spent at (j,e) is determined by e. Each step uses
the same budget and digit tests as the recursive function visit.
-/

variable {H h j e : ℕ}

inductive Reach (H : ℕ) : ℕ → ℕ → Prop where
  | start {r : ℕ} (hr : r = 1 ∨ r = 2) : Reach H 1 r
  | step {j e d : ℕ} (parent : Reach H j e) (hd : d < 5)
      (ok : enabled (H - weightFive (e/4)) j e d) :
      Reach H (j+1) (e + period j*d)

theorem Reach.valid (hr : Reach H j e) :
    0 < j ∧ Node e j e ∧ weightFive (e/4) ≤ H := by
  induction hr with
  | start hr =>
    obtain ⟨hl,hu⟩ := first_nodes (le_refl 2)
    rcases hr with rfl|rfl
    · exact ⟨by decide,⟨hl.range,le_rfl,hl.good⟩,show weightFive 0 ≤ H by
        rw [show weightFive 0 = 0 by decide]; omega⟩
    exact ⟨by decide,hu,show weightFive 0 ≤ H by rw [show weightFive 0 = 0 by decide]; omega⟩
  | @step j e d _ hd ok ih =>
    obtain ⟨hj,hn,hw⟩ := ih
    refine ⟨Nat.succ_pos _,child_node hj hn hd ok,?_⟩
    rw [weight_child hn.range hd]
    change weightFive (e/4) + cost d ≤ H
    have := ok.1
    omega

theorem reach_of_node (hj : 0 < j) (hn : Node e j e) (hw : weightFive (e/4) ≤ H) :
    Reach H j e := by
  induction j generalizing e with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|hpos
    · exact .start hn.first
    let a := e % period j
    let d := e / period j
    have hp : Node e j a := hn.parent hpos (Nat.le_succ j)
    have hd : d < 5 := by
      have hh := hn.range
      rw [P_next hpos,mul_comm] at hh
      exact (Nat.div_lt_iff_lt_mul (P_pos _)).mpr hh
    have he : a + period j*d = e := Nat.mod_add_div _ _
    have hb : weightFive (a/4) + cost d = weightFive (e/4) := by
      rw [cost,← weight_child hp.range hd,he]
    have hr := ih (e := a) hpos ⟨hp.range,le_rfl,hp.good⟩ (by omega)
    have ok : enabled (H - weightFive (a/4)) j a d := by
      refine ⟨by omega,?_,?_⟩
      · intro hd0
        have := height hj hn
        rw [hd0,mul_zero,add_zero] at he
        omega
      rw [stride_at hpos,he]
      exact hn.good _ (Nat.lt_succ_self _)
    exact he ▸ Reach.step hr hd ok

/-- All pairs (decimal index tested, partial exponent) at exact weight h. -/
def visits (H h : ℕ) : Set (ℕ × ℕ) :=
  {z | Reach H z.1 z.2 ∧ weightFive (z.2/4) = h}

theorem finite_visits (H h : ℕ) : (visits H h).Finite := by
  refine ((Set.finite_Iic (cap 2 h)).prod (Set.finite_Iic (cap 2 h))).subset ?_
  rintro ⟨j,e⟩ ⟨hr,hw⟩
  obtain ⟨hj,hn,_⟩ := hr.valid
  obtain ⟨hl,hu⟩ := state_bound hj hn hw.le
  exact ⟨hl.trans hu,hu⟩

end EvenPowerDigits.Search.AnyWeight
