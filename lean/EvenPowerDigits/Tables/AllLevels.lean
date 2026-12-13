import EvenPowerDigits.Tables.Before
import EvenPowerDigits.Tables.LastLevel

namespace EvenPowerDigits.Search.Table

noncomputable section

open Finset Lift

/-!
Here the search tree is a set of pairs with no fixed upper bound on
depth. The pair (0,0) is the root. The following lemmas identify the
four entries of Table 2 even for this definition of the tree.
-/

variable {N n j k c m d e : ℕ}

def treeSet (N : ℕ) : Set (ℕ × ℕ) :=
  {z | (z.1 = 0 ∧ z.2 = 0) ∨ (0 < z.1 ∧ Node N z.1 z.2)}

theorem finite_tree (N : ℕ) : (treeSet N).Finite := by
  refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨j,e⟩ (⟨hj,he⟩|⟨hj,hn⟩)
  · exact ⟨le_of_eq_of_le hj (Nat.zero_le _),le_of_eq_of_le he (Nat.zero_le _)⟩
  exact ⟨(AnyWeight.height hj hn).trans hn.cap,hn.cap⟩

/-- At every depth from the decimal length to the exponent, the test
covers the entire power and the exponent is its least representative. -/
theorem full_word (hk : k ≤ e) (hw : 2^e < 10^k) :
    (k,e) ∈ treeSet N ↔ e ≤ N ∧ admissible (2^e) := by
  have hp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hw
    exact (by positivity : 0 < 2^e).not_ge (Nat.lt_one_iff.mp hw).le
  have hl : e < period k := by
    have h : e < 4*k := by
      apply lt_of_not_ge
      intro hg
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hg
      rw [pow_mul] at hh
      exact hw.not_ge ((Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) k).trans hh)
    have : k-1 < 5^(k-1) := Nat.lt_pow_self (by decide)
    unfold period
    omega
  have hr : R k e = 2^e := (R_of_congr hp hk (Nat.ModEq.refl _)).symm.trans (Nat.mod_eq_of_lt hw)
  simp only [treeSet,Set.mem_ofPred_eq,hp,hp.ne',false_and,false_or,true_and]
  constructor
  · intro hn
    have hd := hn.good
    rw [hr] at hd
    exact ⟨hn.cap,(low_iff hw).mp hd⟩
  rintro ⟨hh,hd⟩
  exact ⟨hl,hh,by rw [hr]; exact (low_iff hw).mpr hd⟩

theorem at_length (he : 0 < e) :
    (((10:ℕ).digits (2^e)).length,e) ∈ treeSet N ↔ e ≤ N ∧ admissible (2^e) := by
  refine full_word ?_ ?_
  · exact (Nat.digits_length_le_iff (by decide) _).mpr
      (Nat.pow_lt_pow_left (by decide) he.ne')
  exact (Nat.digits_length_le_iff (by decide) _).mp le_rfl

/-- At the index equal to the exponent the low-digit test is exact. -/
theorem diagonal (he : 0 < e) :
    (e,e) ∈ treeSet N ↔ e ≤ N ∧ admissible (2^e) :=
  full_word le_rfl (Nat.pow_lt_pow_left (by decide) he.ne')

theorem Row.upper (h : Row N n j c m d) (hj : j < 80) (he : (k,e) ∈ treeSet N) :
    k ≤ j := by
  rcases he with ⟨hk,_⟩|⟨_,hn⟩
  · exact le_of_eq_of_le hk (Nat.zero_le _)
  by_contra! hlt
  have hh := h.later (j+1) (Nat.lt_succ_self j) hj
  rw [count,if_neg (Nat.succ_ne_zero j)] at hh
  exact (card_pos.mpr ⟨_,mem_nodes.mpr (hn.parent (Nat.succ_pos j) hlt)⟩).ne' hh

private def layer (N i : ℕ) : Finset (ℕ × ℕ) :=
  if i = 0 then {(0,0)} else (nodes N i).image fun e => (i,e)

private theorem mem_layer (i : ℕ) :
    (k,e) ∈ layer N i ↔ k = i ∧ (k,e) ∈ treeSet N := by
  by_cases hi : i = 0
  · subst i
    simp [layer,treeSet]
    rintro rfl
    simp
  simp only [layer,if_neg hi,mem_image,mem_nodes,Prod.mk.injEq,treeSet,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,hn,rfl,rfl⟩
    exact ⟨rfl,.inr ⟨Nat.pos_of_ne_zero hi,hn⟩⟩
  rintro ⟨rfl,⟨h,_⟩|⟨_,hn⟩⟩
  · contradiction
  exact ⟨e,hn,rfl,rfl⟩

private theorem card_layer (N i : ℕ) : (layer N i).card = count N i := by
  rw [layer,count]
  split
  · exact card_singleton _
  exact card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)

theorem Row.size_tree (h : Row N n j c m d) (hj : j < 80) :
    (treeSet N).ncard = n := by
  have hd : (↑(range 81) : Set ℕ).PairwiseDisjoint (layer N) := by
    intro i _ k _ hi
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ ha hb
    exact hi (((mem_layer i).mp ha).1.symm.trans ((mem_layer k).mp hb).1)
  have he : treeSet N = ↑((range 81).biUnion (layer N)) := by
    ext ⟨k,e⟩
    simp only [mem_coe,mem_biUnion,mem_range,mem_layer]
    exact ⟨fun hk => ⟨k,by have := h.upper hj hk; omega,rfl,hk⟩,fun ⟨_,_,_,hk⟩ => hk⟩
  rw [he,Set.ncard_coe_finset,card_biUnion hd]
  simpa only [card_layer,total] using h.size

def AllLevels (N n j c m d : ℕ) : Prop :=
  (treeSet N).ncard = n ∧ IsGreatest (Prod.fst '' treeSet N) j ∧
  {e | (11,e) ∈ treeSet N}.ncard = 18056 ∧ {e | (j,e) ∈ treeSet N}.ncard = c ∧
  (j,m) ∈ treeSet N ∧ passesLow j (2^m) ∧ digit (2^m) j = d

theorem nonroot (N : ℕ) (hj : 0 < j) : {e | (j,e) ∈ treeSet N}.ncard = count N j := by
  have he : {e | (j,e) ∈ treeSet N} = ↑(nodes N j) := by
    ext e
    simp [treeSet,hj.ne',hj]
  rw [he,Set.ncard_coe_finset,count,if_neg hj.ne']

theorem Row.all_levels (h : Row N n j c m d) (hj : 0 < j) (hu : j < 80) :
    AllLevels N n j c m d := by
  have hm : (j,m) ∈ treeSet N := Or.inr ⟨hj,h.witness⟩
  refine ⟨h.size_tree hu,⟨⟨_,hm,rfl⟩,?_⟩,(nonroot N (by decide : 0 < 11)).trans h.subtrees,
    (nonroot N hj).trans h.last,hm,(h.sharp hj hu (AnyWeight.height hj h.witness)).1.2.1,h.next_digit⟩
  rintro _ ⟨⟨k,e⟩,he,rfl⟩
  exact h.upper hu he

/-- All descendants of the node (k,e), including the node itself. -/
def branch (N k e : ℕ) : Finset (ℕ × ℕ) :=
  (finite_tree N).toFinset.filter fun x => k ≤ x.1 ∧ x.2 % period k = e

theorem branches_disjoint (N k : ℕ) :
    (↑(nodes N k) : Set ℕ).PairwiseDisjoint (branch N k) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hi hj
  exact h ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)

theorem branches_cover (N : ℕ) (hk : 0 < k) :
    (nodes N k).biUnion (branch N k) =
      (finite_tree N).toFinset.filter (fun x => k ≤ x.1) := by
  ext ⟨j,e⟩
  simp only [mem_biUnion,mem_nodes,branch,mem_filter,Set.Finite.mem_toFinset]
  constructor
  · exact fun ⟨_,_,ht,hk',_⟩ => ⟨ht,hk'⟩
  rintro ⟨ht,h⟩
  have hn : Node N j e := by
    rcases ht with ⟨hh,_⟩|⟨_,hn⟩
    · exact (hk.not_ge (h.trans hh.le)).elim
    exact hn
  exact ⟨_,hn.parent hk h,ht,h,rfl⟩

/-- Count the levels strictly above k once, then sum over disjoint
subtrees. The root is included even when N = 0. -/
theorem split_at (N : ℕ) (hk : 0 < k) :
    (treeSet N).ncard = (∑ i ∈ range k, count N i) +
      ∑ e ∈ nodes N k, (branch N k e).card := by
  let s := (finite_tree N).toFinset
  have hl (i : ℕ) : (s.filter fun x => x.1 = i) = layer N i := by
    ext ⟨a,b⟩
    rw [mem_filter,mem_layer]
    simp only [s,Set.Finite.mem_toFinset,and_comm]
  have hc : (∑ i ∈ range k, count N i) = (s.filter fun x => x.1 < k).card := by
    simpa only [hl,card_layer,mem_range] using
      sum_card_fiberwise_eq_card_filter s (range k) Prod.fst
  rw [hc,← card_biUnion (branches_disjoint N k),branches_cover N hk]
  have hs := card_filter_add_card_filter_not (s := s) (fun x => x.1 < k)
  simp only [Nat.not_lt] at hs
  rw [hs]
  exact Set.ncard_eq_toFinset_card _ (finite_tree N)

theorem partition11 (hn : period 11 ≤ N+1) :
    (nodes N 11).card = 18056 ∧
    (↑(nodes N 11) : Set ℕ).PairwiseDisjoint (branch N 11) ∧
    (treeSet N).ncard = 12037 + ∑ e ∈ nodes N 11, (branch N 11 e).card := by
  have hh : count N 11 = 18056 := (before_cutoff hn (by decide)).trans (by decide)
  rw [count,if_neg (by decide)] at hh
  refine ⟨hh,branches_disjoint _ _,?_⟩
  rw [split_at N (by decide : 0 < 11)]
  apply congrArg (· + ∑ e ∈ nodes N 11, (branch N 11 e).card)
  have h : (∑ i ∈ range 11, count N i) = ∑ i ∈ range 11, firstLevels.getD i 0 := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    exact before_cutoff ((Nat.le_of_dvd (P_pos _) (P_mono hi'.le)).trans hn) (by omega)
  rw [h]
  simp only [sum_range_succ,sum_range_zero]
  decide +kernel

end
end EvenPowerDigits.Search.Table
