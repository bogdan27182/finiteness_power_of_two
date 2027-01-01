module

public import EvenPowerDigits.Dimension.Paper.Partition

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {M m s L : ℕ} {l : ℕ → ℕ} {J : Finset ℕ}

def chosen (L : ℕ) (l : ℕ → ℕ) (J : Finset ℕ) := (range L).filter fun i => l i ∈ J
def gaps (L : ℕ) (l : ℕ → ℕ) (J : Finset ℕ) := (range L).filter fun i => l i ∉ J

namespace Partition

theorem lt (h : Partition M s J L l) {i j : ℕ} (hij : i < j) (hj : j ≤ L) : l i < l j := by
  induction j, hij using Nat.le_induction with
  | base => exact (h.step i hj).1
  | succ k _ ih =>
    exact (ih (by omega)).trans (h.step k hj).1

theorem inj (h : Partition M s J L l) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (he : l i = l j) : i = j := by
  rcases lt_trichotomy i j with ht|ht|ht
  · exact ((h.lt ht hj).ne he).elim
  · exact ht
  exact ((h.lt ht hi).ne he.symm).elim

theorem bound (h : Partition M s J L l) {i : ℕ} (hi : i ≤ L) : l i ≤ M := by
  rcases hi.eq_or_lt with rfl|ht
  · exact h.stop.le
  exact (h.lt ht le_rfl).le.trans_eq h.stop

theorem length (h : Partition M s J L l) {i : ℕ} (hi : i < L) (hx : l i ∈ J) :
    l (i+1) = l i + s := by
  obtain ⟨j,hj,heq,hw⟩ := h.preserve _ hx
  obtain rfl := h.inj hj.le hi.le heq
  exact hw

theorem size (h : Partition M s J L l) : (chosen L l J).card = J.card := by
  refine card_bij (fun i _ => l i) (fun i hi => (mem_filter.mp hi).2) ?_ ?_
  · intro i hi j hj
    exact h.inj (mem_range.mp (mem_filter.mp hi).1).le (mem_range.mp (mem_filter.mp hj).1).le
  intro x hx
  obtain ⟨i,hi,he,_⟩ := h.preserve _ hx
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he.symm ▸ hx⟩,he⟩

theorem gap_length (h : Partition M s J L l) :
    (∑ i ∈ gaps L l J, ((l (i+1):ℝ)-l i)) = M - (s:ℝ)*J.card := by
  let f := fun i => ((l (i+1):ℝ)-l i)
  have hc : ∑ i ∈ chosen L l J, f i = (s:ℝ)*J.card := by
    refine (sum_congr rfl (g := fun _ => (s:ℝ)) ?_).trans ?_
    · intro i hi
      obtain ⟨hi,hx⟩ := mem_filter.mp hi
      simp [f,h.length (mem_range.mp hi) hx]
    rw [sum_const,h.size,nsmul_eq_mul,mul_comm]
  have hh : ∑ i ∈ chosen L l J, f i + ∑ i ∈ gaps L l J, f i = (M:ℝ) := by
    change ∑ i ∈ (range L) with l i ∈ J, f i + ∑ i ∈ (range L) with ¬l i ∈ J, f i = _
    rw [sum_filter_add_sum_filter_not,show ∑ i ∈ range L, f i = (l L:ℝ)-l 0 from
      sum_range_sub (fun i => (l i:ℝ)) L,h.start,h.stop]
    simp
  rw [hc,add_comm] at hh
  exact eq_sub_of_add_eq hh

end Partition

theorem grid_gap {x y : ℕ} (hx : x ∈ grid m s) (hy : y ∈ grid m s)
    (hlt : x < y) : x+s ≤ y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hh : i < j := lt_of_not_ge (fun h => hlt.not_ge (Nat.mul_le_mul_right _ h))
  simpa only [add_mul,one_mul] using Nat.mul_le_mul_right s (show i+1 ≤ j from hh)

/-- A gap shorter than s must touch the left or right endpoint of a selected interval. -/
theorem Partition.short (h : Partition M s J L l) (hc : 2*J.card ≤ m)
    (ha : ∀ i ≤ L, l i ∈ cuts m s J) :
    ((gaps L l J).filter fun i => l (i+1) < l i + s).card ≤ m := by
  let X := (range L).filter fun i => l i ∈ J.image (· + s)
  let Y := (range L).filter fun i => l (i+1) ∈ J
  have hx : X.card ≤ J.card := by
    refine le_trans (card_le_card_of_injOn l (t := J.image (· + s))
      (s := X) (fun _ hi => (mem_filter.mp hi).2) ?_) card_image_le
    exact fun _ hi _ hj =>
      h.inj (mem_range.mp (mem_filter.mp hi).1).le (mem_range.mp (mem_filter.mp hj).1).le
  have hy : Y.card ≤ J.card := by
    refine card_le_card_of_injOn (fun i => l (i+1)) (fun _ hi => (mem_filter.mp hi).2) ?_
    exact fun _ hi _ hj he => Nat.succ.inj (h.inj
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) he)
  refine le_trans (card_le_card (t := X ∪ Y) ?_)
    ((card_union_le X Y).trans (by omega))
  intro i hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  rw [mem_union]
  rcases mem_union.mp (mem_filter.mp (ha i hi'.le)).1 with h₁|h₁
  · have hg₁ := (mem_union.mp h₁).resolve_right hg
    rcases mem_union.mp (mem_filter.mp (ha (i+1) hi')).1 with h₂|h₂
    · exact Or.inr (mem_filter.mpr ⟨hi,(mem_union.mp h₂).resolve_left fun he =>
        hl.not_ge (grid_gap hg₁ he (h.step _ hi').1)⟩)
    obtain ⟨x,hx,he⟩ := mem_image.mp h₂
    have := (mem_filter.mp (ha i hi'.le)).2 x hx
    have := (h.step i hi').1
    omega
  exact Or.inl (mem_filter.mpr ⟨hi,h₁⟩)

end
end EvenPowerDigits.Dim.Paper
