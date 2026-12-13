import EvenPowerDigits.Search.Sparse

/-! Exact node counts for Section 8. The definition of a node here
uses only a residue, the cutoff and the admissible-digit predicate. -/

namespace EvenPowerDigits.Search

open Finset Lift
open scoped Classical

variable {N j k e z d : ℕ}

def R (j e : ℕ) := 2^(e + period j) % 10^j

theorem R_succ (j e : ℕ) : R (j+1) e = canonical j e := rfl

theorem P_pos (j : ℕ) : 0 < period j := by unfold period; positivity

theorem P_ge (j : ℕ) : j ≤ period j := by
  cases j with
  | zero => omega
  | succ j => exact shift_period j

theorem P_mono (h : j ≤ k) : period j ∣ period k :=
  Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.sub_le_sub_right h _))

theorem P_next (hj : 0 < j) : period (j+1) = period j*5 := by
  rw [period,period,Nat.add_sub_cancel,mul_assoc,← pow_succ,Nat.sub_add_cancel hj]

theorem R_of_congr (hj : 0 < j) (hm : j ≤ z) (hc : z ≡ e [MOD period j]) :
    2^z % 10^j = R j e := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact canonical_spec i e hm hc

theorem R_short (hj : 0 < j) (hk : j ≤ k) (hc : z ≡ e [MOD period j]) :
    R k z % 10^j = R j e := by
  rw [R,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)]
  apply R_of_congr hj (hk.trans ((P_ge _).trans (Nat.le_add_left _ _)))
  exact (Nat.ModEq.of_dvd (P_mono hk) (by simp [Nat.ModEq] :
    z + period k ≡ z [MOD period k])).trans hc

theorem R_short_congr (hj : 0 < j) (hk : j ≤ k) (hc : z ≡ e [MOD period j]) :
    R k z ≡ R j e [MOD 10^j] :=
  (R_short hj hk hc).trans (Nat.mod_eq_of_lt (by unfold R; exact Nat.mod_lt _ (by positivity))).symm

theorem digit_R (hj : j < 80) (he : z ≡ 2^(e+period 80) [MOD modulus]) :
    digit (R (j+1) e) j = z/10^j%10 := by
  have hh : z % 10^(j+1) = R (j+1) e := by
    refine Eq.trans (he.of_dvd (pow_dvd_pow 10 hj)) ?_
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hj)]
    exact R_short (Nat.succ_pos _) hj (Nat.ModEq.refl _)
  rw [← hh,digit,pow_succ,Nat.mod_mul_right_div_self,Nat.mod_mod]

structure Node (N j e : ℕ) : Prop where
  range : e < period j
  cap : e ≤ N
  good : passesLow j (R j e)

theorem Node.parent (hz : Node N k z) (hj : 0 < j) (h : j ≤ k) :
    Node N j (z % period j) :=
  ⟨Nat.mod_lt _ (P_pos _),(Nat.mod_le _ _).trans hz.cap,
    (hz.good.take h).congr (R_short_congr hj h (Nat.mod_modEq _ _).symm)⟩

theorem lift_lt (hj : 0 < j) (he : e < period j) (hd : d < 5) :
    e + period j*d < period (j+1) := by
  rw [P_next hj]
  have h := Nat.mul_le_mul_left (period j) (show d+1 ≤ 5 from hd)
  rw [Nat.mul_succ] at h
  omega

theorem Node.lift (he : Node N j e) (hj : 0 < j) (hd : d < 5) :
    Node N (j+1) (e + period j*d) ↔
      digit (R (j+1) (e+period j*d)) j < 5 ∧ e+period j*d ≤ N := by
  constructor
  · intro hn
    exact ⟨hn.good _ (Nat.lt_succ_self _),hn.cap⟩
  rintro ⟨h,hc⟩
  refine ⟨lift_lt hj he.range hd,hc,fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · have hh := R_short_congr hj (Nat.le_succ j)
      (by simp [Nat.ModEq] : e + period j*d ≡ e [MOD period j])
    exact (he.good.congr hh.symm) i hi
  exact h

noncomputable def nodes (N j : ℕ) := (range (period j)).filter fun e => Node N j e

@[simp] theorem mem_nodes : e ∈ nodes N j ↔ Node N j e := by
  rw [nodes,mem_filter,mem_range]
  exact and_iff_right_of_imp Node.range

noncomputable def descendants (N k j e : ℕ) :=
  (nodes N k).filter fun z => j ≤ k ∧ z % period j = e

@[simp] theorem mem_descendants :
    z ∈ descendants N k j e ↔ Node N k z ∧ j ≤ k ∧ z % period j = e := by
  rw [descendants,mem_filter,mem_nodes]

noncomputable def tally (N k j e : ℕ) := (descendants N k j e).card

theorem tally_invalid (hj : 0 < j) (he : ¬ Node N j e) (k : ℕ) :
    tally N k j e = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨hvalid,hk,rfl⟩ := mem_descendants.mp hz
  exact he (hvalid.parent hj hk)

theorem Node.tally_self (he : Node N j e) : tally N j j e = 1 := by
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext z
  rw [mem_descendants,mem_singleton]
  constructor
  · rintro ⟨hz,_,hh⟩
    rwa [Nat.mod_eq_of_lt hz.range] at hh
  rintro rfl
  exact ⟨he,le_rfl,Nat.mod_eq_of_lt he.range⟩

theorem tally_early (h : k < j) (N e : ℕ) : tally N k j e = 0 := by
  rw [tally,card_eq_zero]
  exact eq_empty_of_forall_notMem fun _ hz => h.not_ge (mem_descendants.mp hz).2.1

theorem Node.descend (he : Node N j e) (hj : 0 < j) (hjk : j < k) :
    descendants N k j e =
      (Finset.range 5).biUnion (fun d => descendants N k (j+1) (e + period j*d)) := by
  ext z
  rw [mem_descendants,mem_biUnion]
  constructor
  · rintro ⟨hz,_,heq⟩
    let x := z % period (j+1)
    have h₀ : x < period j*5 := by rw [← P_next hj]; exact Nat.mod_lt _ (P_pos _)
    have h₁ : x % period j = e := (Nat.mod_mod_of_dvd _ (P_mono (Nat.le_succ j))).trans heq
    refine ⟨x / period j,mem_range.mpr ((Nat.div_lt_iff_lt_mul (P_pos _)).mpr ?_),
      mem_descendants.mpr ⟨hz,hjk,?_⟩⟩
    · rwa [mul_comm]
    rw [← h₁,Nat.mod_add_div]
  rintro ⟨d,_,hd⟩
  obtain ⟨hz,_,hh⟩ := mem_descendants.mp hd
  refine ⟨hz,hjk.le,?_⟩
  rw [← Nat.mod_mod_of_dvd z (P_mono (Nat.le_succ j)),hh,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he.range]

/-- Every child has a unique parent. The representative cannot decrease. -/
theorem Node.split (he : Node N j e) (hj : 0 < j) (k : ℕ) :
    tally N k j e = (if j = k then 1 else 0) +
      ∑ d ∈ Finset.range 5, tally N k (j+1) (e + period j*d) := by
  rcases le_or_gt k j with h|h
  · rw [sum_eq_zero (fun d _ => tally_early (Nat.lt_succ_of_le h) N _),add_zero]
    rcases h.eq_or_lt with rfl|h
    · rw [if_pos rfl,he.tally_self]
    rw [if_neg h.ne',tally_early h]
  rw [if_neg h.ne,zero_add,tally,he.descend hj h,card_biUnion]
  · rfl
  intro d _ d' _ hn
  apply disjoint_left.mpr
  intro z hz hz'
  have h₁ := (mem_descendants.mp hz).2.2
  have h₂ := (mem_descendants.mp hz').2.2
  exact hn (Nat.eq_of_mul_eq_mul_left (P_pos _) (Nat.add_left_cancel (h₁.symm.trans h₂)))

theorem first_nodes (hN : 2 ≤ N) : Node N 1 1 ∧ Node N 1 2 :=
  ⟨⟨by decide,by omega,(bad_iff.mp (by decide))⟩,⟨by decide,hN,(bad_iff.mp (by decide))⟩⟩

theorem Node.first (h : Node N 1 e) : e = 1 ∨ e = 2 := by
  have hv : e < 4 := h.range
  have hh := h.good 0 (by decide)
  interval_cases e <;> first | decide | exact (by norm_num [R,digit,period] at hh)

theorem nodes_card (N : ℕ) (hk : 0 < k) :
    (nodes N k).card = tally N k 1 1 + tally N k 1 2 := by
  have he : nodes N k = descendants N k 1 1 ∪ descendants N k 1 2 := by
    ext z
    rw [mem_nodes,mem_union,mem_descendants,mem_descendants]
    constructor
    · intro hz
      rcases (hz.parent (by decide : 0 < 1) hk).first with h|h
      · exact .inl ⟨hz,hk,h⟩
      exact .inr ⟨hz,hk,h⟩
    exact fun h => h.elim And.left And.left
  rw [he,card_union_of_disjoint]
  · rfl
  apply disjoint_left.mpr
  intro z h₁ h₂
  exact absurd ((mem_descendants.mp h₁).2.2.symm.trans (mem_descendants.mp h₂).2.2) (by decide)

end EvenPowerDigits.Search
