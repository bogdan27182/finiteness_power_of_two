module

public import EvenPowerDigits.Dimension.Paper.Selection

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

/-- Consecutive endpoints in a subdivision which leaves the selected intervals intact. -/
structure Partition (M s : ℕ) (J : Finset ℕ) (L : ℕ) (l : ℕ → ℕ) : Prop where
  start : l 0 = 0
  stop : l L = M
  step : ∀ i < L, l i < l (i+1) ∧ l (i+1) ≤ l i + s
  preserve : ∀ x ∈ J, ∃ i < L, l i = x ∧ l (i+1) = x+s

variable {M m s L : ℕ} {l : ℕ → ℕ} {J : Finset ℕ}

def grid (m s : ℕ) := (range (m+1)).image (· * s)

def cuts (m s : ℕ) (J : Finset ℕ) :=
  (grid m s ∪ J ∪ J.image (· + s)).filter fun z => ∀ j ∈ J, z ≤ j ∨ j+s ≤ z

theorem cuts_size (h : 2*J.card ≤ m) : (cuts m s J).card ≤ 2*m+1 := by
  have hh : (grid m s).card ≤ m+1 := card_image_le.trans (card_range _).le
  have ht : (J.image (· + s)).card ≤ J.card := card_image_le
  have := card_union_le (grid m s) J
  have := card_union_le (grid m s ∪ J) (J.image (· + s))
  unfold cuts
  exact (card_filter_le _ _).trans (by omega)

theorem cuts_endpoints (hm : m*s = M) (hj : Intervals M 0 s J) :
    0 ∈ cuts m s J ∧ M ∈ cuts m s J ∧ (∀ x ∈ cuts m s J, x ≤ M) := by
  have first : 0 ∈ grid m s := mem_image.mpr ⟨0,mem_range.mpr (by omega),zero_mul _⟩
  have last : M ∈ grid m s := mem_image.mpr ⟨m,mem_range.mpr (by omega),hm⟩
  refine ⟨mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ first),
      fun _ _ => Or.inl (Nat.zero_le _)⟩,
    mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ last),fun t ht => Or.inr (hj.upper t ht)⟩,?_⟩
  intro x hx
  rcases mem_union.mp (mem_filter.mp hx).1 with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (Nat.mul_le_mul_right s (Nat.le_of_lt_succ (mem_range.mp hi))).trans_eq hm
    exact (Nat.le_add_right _ _).trans (hj.upper _ h)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact hj.upper _ hi

theorem cuts_selected (hj : Intervals M 0 s J) {x : ℕ} (hx : x ∈ J) :
    x ∈ cuts m s J ∧ x+s ∈ cuts m s J := by
  constructor
  · refine mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ hx),?_⟩
    intro j h
    exact (le_or_gt x j).imp_right (hj.apart _ h _ hx)
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩),?_⟩
  intro j h
  rcases le_or_gt j x with h'|h'
  · exact Or.inr (by omega)
  exact Or.inl (hj.apart _ hx _ h h')

theorem cuts_gap (hs : 1 ≤ s) (hm : m*s = M) (hj : Intervals M 0 s J)
    {x y : ℕ} (hx : x ∈ cuts m s J) (hy : y ∈ cuts m s J)
    (hxy : ∀ z ∈ cuts m s J, z ≤ x ∨ y ≤ z) : y ≤ x+s := by
  by_contra! h
  have hb := (cuts_endpoints hm hj).2.2 _ hy
  let z := (x/s+1)*s
  have h₁ : x < z ∧ z ≤ x+s := by
    have := Nat.div_add_mod x s
    have := Nat.mod_lt x hs
    unfold z
    rw [add_mul,one_mul,mul_comm (x/s)]
    omega
  have hz : z ∈ grid m s := mem_image.mpr ⟨x/s+1,mem_range.mpr (by
    have : x/s < m := (Nat.div_lt_iff_lt_mul hs).mpr (by omega)
    omega),rfl⟩
  have hn : ¬ ∀ j ∈ J, z ≤ j ∨ j+s ≤ z := fun ht => by
    have := hxy z (mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hz),ht⟩)
    omega
  push Not at hn
  obtain ⟨j,hj',hl,hu⟩ := hn
  obtain ⟨hjl,hju⟩ := cuts_selected (m := m) hj hj'
  have := hxy _ hjl
  have := hxy _ hju
  have := (mem_filter.mp hx).2 j hj'
  have := (mem_filter.mp hy).2 j hj'
  omega

/-- Retain the grid points outside the interiors of the selected intervals and
insert both of their endpoints. -/
theorem partition (hs : 1 ≤ s) (hm : m*s = M) (hj : Intervals M 0 s J)
    (hc : 2*J.card ≤ m) :
    ∃ (L : ℕ) (l : ℕ → ℕ), L ≤ 2*m ∧ Partition M s J L l ∧
      ∀ i ≤ L, l i ∈ cuts m s J := by
  let A := cuts m s J
  obtain ⟨h0,hM,hb⟩ := cuts_endpoints hm hj
  let L := A.card-1
  have hn : A.card = L+1 := Nat.sub_add_cancel (card_pos.mpr ⟨0,h0⟩) |>.symm
  let e := A.orderEmbOfFin hn
  let l := fun i => if h : i ≤ L then e ⟨i,Nat.lt_succ_of_le h⟩ else M
  have mem (i : ℕ) (hi : i ≤ L) : l i ∈ A := by
    rw [show l i = e ⟨i,Nat.lt_succ_of_le hi⟩ from dif_pos hi]
    exact orderEmbOfFin_mem A hn _
  have hit {x : ℕ} (hx : x ∈ A) : ∃ i ≤ L, l i = x := by
    have hh : x ∈ Set.range e := by rw [show Set.range e = ↑A from range_orderEmbOfFin A hn]; exact hx
    obtain ⟨⟨i,hi⟩,rfl⟩ := hh
    exact ⟨i,Nat.le_of_lt_succ hi,dif_pos (Nat.le_of_lt_succ hi)⟩
  have lt {i j : ℕ} (h : i < j) (hj : j ≤ L) : l i < l j := by
    have hi := h.le.trans hj
    rw [show l i = e ⟨i,Nat.lt_succ_of_le hi⟩ from dif_pos hi,show l j = e ⟨j,Nat.lt_succ_of_le hj⟩ from dif_pos hj]
    exact e.strictMono (Fin.mk_lt_mk.mpr h)
  have le {i j : ℕ} (h : i ≤ j) (hj : j ≤ L) : l i ≤ l j := by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    exact (lt h hj).le
  have hL : l L = M := by
    obtain ⟨i,hi,heq⟩ := hit hM
    exact le_antisymm (hb _ (mem _ le_rfl)) (heq.ge.trans (le hi le_rfl))
  have he (i : ℕ) (hi : i < L) (x) (hx : x ∈ A) : x ≤ l i ∨ l (i+1) ≤ x := by
    obtain ⟨j,hj,rfl⟩ := hit hx
    rcases le_or_gt j i with h|h
    · exact Or.inl (le h hi.le)
    exact Or.inr (le h hj)
  refine ⟨L,l,?_,⟨?_,hL,?_,?_⟩,mem⟩
  · have : A.card ≤ 2*m+1 := cuts_size hc
    omega
  · obtain ⟨i,hi,hh⟩ := hit h0
    exact Nat.eq_zero_of_le_zero ((le (Nat.zero_le _) hi).trans_eq hh)
  · intro i hi
    exact ⟨lt (Nat.lt_succ_self _) hi,cuts_gap hs hm hj (mem _ hi.le) (mem _ hi) (he i hi)⟩
  intro x hx
  obtain ⟨hx',hx''⟩ := cuts_selected (m := m) hj hx
  obtain ⟨i,hi,heq⟩ := hit hx'
  have hu := hj.upper x hx
  have hi' : i < L := hi.lt_of_ne (by rintro rfl;omega)
  have := he i hi' _ hx''
  have : l i < l (i+1) := lt (Nat.lt_succ_self _) hi'
  have := (mem_filter.mp (mem (i+1) hi')).2 x hx
  exact ⟨i,hi',heq,by omega⟩

end
end EvenPowerDigits.Dim.Paper
