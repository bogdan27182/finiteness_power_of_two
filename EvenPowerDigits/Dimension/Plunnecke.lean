module

public import EvenPowerDigits.Dimension.Counting
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

@[expose] public section


/-! A version of Plünnecke's inequality retaining more than half of
the original set. We use Mathlib's Petridis inequality at a minimizer. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A H : Finset G} {K : ℝ}

theorem petridis_subset (hA : A.Nonempty) (hK : 0 ≤ K) (h : ((A+H).card:ℝ) ≤ K * A.card) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ k : ℕ, ((X+k • H).card:ℝ) ≤ K^k * X.card := by
  let S := A.powerset.filter fun X => X.Nonempty
  have ha : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hA⟩
  let g := fun X : Finset G => ((X+H).card:ℝ) / X.card
  obtain ⟨X,hx,hmin⟩ := S.exists_min_image g ⟨A,ha⟩
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have hx' := mem_powerset.mp hx
  have hX := size_pos hp
  have h' : ((X+H).card:ℝ) ≤ K * X.card :=
    (div_le_iff₀ hX).mp ((hmin A ha).trans ((div_le_iff₀ (size_pos hA)).mpr h))
  have hm (Y : Finset G) (hy : Y ⊆ X) :
      (X+H).card * Y.card ≤ (Y+H).card * X.card := by
    rcases Y.eq_empty_or_nonempty with rfl|hy'
    · simp
    have hh := hmin Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans hx'),hy'⟩)
    exact_mod_cast (div_le_div_iff₀ hX (size_pos hy')).mp hh
  refine ⟨X,hx',hp,?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,← add_assoc,add_comm X (k • H)]
    rw [add_comm X (k • H)] at ih
    have hb : (((k • H + X + H).card):ℝ) * X.card ≤
        ((X+H).card:ℝ) * (k • H + X).card := by
      exact_mod_cast pluennecke_petridis_inequality_add (k • H) hm
    apply le_of_mul_le_mul_right _ hX
    refine (hb.trans (mul_le_mul h' ih (by positivity) (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring

/-- Lemma 5.6. Take a largest admissible subset. If the remainder has at
least half the size, it supplies a disjoint nonempty extension. -/
theorem plunnecke (hA : A.Nonempty) (hK : 0 ≤ K)
    (h : ((A+H).card:ℝ) ≤ K * A.card) (k : ℕ) :
    ∃ X ⊆ A, (A.card:ℝ)/2 < X.card ∧ ((X+k • H).card:ℝ) ≤ (2*K)^k * X.card := by
  classical
  let S := A.powerset.filter fun X => ((X+k • H).card:ℝ) ≤ (2*K)^k * X.card
  have hs : ∅ ∈ S := by simp [S]
  obtain ⟨X,hx,hmax⟩ := S.exists_max_image Finset.card ⟨∅,hs⟩
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  have hx' := mem_powerset.mp hx
  refine ⟨X,hx',?_,hb⟩
  by_contra! hsmall
  have he : ((A \ X).card:ℝ) + X.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hx'
  have hr : (A \ X).Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < (A \ X).card by linarith [size_pos hA]))
  have h2 : (((A \ X)+H).card:ℝ) ≤ 2*K * (A \ X).card := by
    apply le_trans (Nat.cast_le.mpr (card_le_card (add_subset_add sdiff_subset (Subset.rfl))))
    refine h.trans ?_
    rw [mul_comm 2 K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  obtain ⟨Y,hy,hY,hk⟩ := petridis_subset hr (by positivity) h2
  have hd : Disjoint X Y := disjoint_left.mpr fun _ hx hy' => (mem_sdiff.mp (hy hy')).2 hx
  have hxy : X ∪ Y ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hx' (hy.trans sdiff_subset)),?_⟩
    rw [union_add,card_union_of_disjoint hd,Nat.cast_add,mul_add]
    exact (by exact_mod_cast card_union_le _ _ :
      ((X + k • H ∪ (Y + k • H)).card:ℝ) ≤ (X+k • H).card + (Y+k • H).card).trans
      (add_le_add hb (hk k))
  have hh := hmax _ hxy
  rw [card_union_of_disjoint hd] at hh
  have := card_pos.mpr hY
  omega

end EvenPowerDigits.Dim
