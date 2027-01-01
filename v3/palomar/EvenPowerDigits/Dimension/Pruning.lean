module

public import EvenPowerDigits.Dimension.Lifts

@[expose] public section


/-! Regularization for the growth argument. Only the positions of splits
are needed here. We prune the tree upwards, keeping whole subtrees at
each step. This avoids paying for the precise number of children. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise Classical

variable {P m t u : ℕ} {X Y Z : Finset (Level P m)}

/-- The retained leaves form a union of whole subtrees at depth t. -/
def Whole (t : ℕ) (Y X : Finset (Level P m)) : Prop :=
  Y ⊆ X ∧ ∀ x ∈ Y, ∀ y ∈ X, proj t y = proj t x → y ∈ Y

variable [NeZero P]

theorem Whole.trans (h : Whole t Z Y) (h' : Whole u Y X) (htu : t ≤ u) :
    Whole u Z X :=
  ⟨h.1.trans h'.1, fun x hx y hy he =>
    h.2 x hx y (h'.2 x (h.1 hx) y hy he) (proj_mono htu he)⟩

theorem Whole.splits (h : Whole t Y X) (htu : t ≤ u) (hs : Splits X u) :
    Splits Y u := by
  intro x hx
  obtain ⟨y,hy,he,hn⟩ := hs x (h.1 hx)
  exact ⟨y,h.2 x hx y hy (proj_mono htu he),he,hn⟩

theorem Whole.slice (h : Whole t Y X) (htu : t ≤ u) {x : Level P m} (hx : x ∈ Y) :
    Dim.slice Y u x = Dim.slice X u x := by
  ext y
  simp only [mem_slice]
  exact ⟨fun ⟨hy,he⟩ => ⟨h.1 hy,he⟩, fun ⟨hy,he⟩ => ⟨h.2 x hx y hy (proj_mono htu he),he⟩⟩

theorem Whole.lifts (h : Whole t Y X) (htu : t ≤ u) {x : Level P m} (hx : x ∈ Y) (v : ℕ) :
    Dim.lifts Y u v x = Dim.lifts X u v x := by
  unfold Dim.lifts
  rw [h.slice htu hx]

theorem image_step (t : ℕ) (X : Finset (Level P m)) :
    (X.image (proj (t+1))).card ≤ P * (X.image (proj t)).card := by
  let A := X.image (proj (t+1))
  let B := X.image (proj t)
  have he (x) (hx : x ∈ A) : proj t x ∈ B := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [proj_proj (Nat.le_succ t)]
    exact mem_image_of_mem _ ha
  have hc : ∀ b ∈ B, (A.filter fun x => proj t x = b).card ≤ P := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hh := lifts_card (Nat.le_succ t) X a
    rw [show t.succ-t=1 by omega,pow_one] at hh
    apply le_trans _ hh
    apply card_le_card
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [proj_proj (Nat.le_succ t)] at he
    exact mem_lifts.mpr ⟨y,hy,he,rfl⟩
  have hh := sum_fiberwise_of_maps_to he (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hh
  calc
    _ = ∑ b ∈ B, (A.filter fun x => proj t x = b).card := hh.symm
    _ ≤ ∑ _b ∈ B, P := sum_le_sum hc
    _ = _ := by simp [B,mul_comm]

private def fork (X : Finset (Level P m)) (t : ℕ) (x : Level P m) :=
  ∃ y ∈ X, proj t y = proj t x ∧ proj (t+1) y ≠ proj (t+1) x

omit [NeZero P] in
private theorem fork_same {x y : Level P m} (hx : x ∈ X) (he : proj t y = proj t x) :
    fork X t x → fork X t y := by
  rintro ⟨z,hz,hz',hn⟩
  by_cases h : proj (t+1) z = proj (t+1) y
  · have hc : proj (t+1) x ≠ proj (t+1) y := fun hh => hn (h.trans hh.symm)
    exact ⟨x,hx,he.symm,hc⟩
  exact ⟨z,hz,hz'.trans he.symm,h⟩

private theorem one_level (hX : X.Nonempty) (t : ℕ) {a b : ℝ} (ha : 1 < a)
    (hp : (P:ℝ) ≤ (a-1)*b) :
    ∃ Z : Finset (Level P m), Z.Nonempty ∧ Whole t Z X ∧
      (((X.image (proj (t+1))).card:ℝ) ≤ a * (Z.image (proj t)).card ∨
       Splits Z t ∧ ((X.image (proj (t+1))).card:ℝ) ≤ a*b * (Z.image (proj t)).card) := by
  let L := X.filter fun x => ¬fork X t x
  let R := X.filter fun x => fork X t x
  have hl : Whole t L X := by
    refine ⟨filter_subset _ _,fun x hx y hy he => ?_⟩
    exact mem_filter.mpr ⟨hy, fun h => (mem_filter.mp hx).2 (fork_same hy he.symm h)⟩
  have hr : Whole t R X := by
    refine ⟨filter_subset _ _,fun x hx y hy he => ?_⟩
    exact mem_filter.mpr ⟨hy, fork_same ((mem_filter.mp hx).1) he (mem_filter.mp hx).2⟩
  have hs : Splits R t := by
    intro x hx
    obtain ⟨y,hy,he,hn⟩ := (mem_filter.mp hx).2
    exact ⟨y,hr.2 x hx y hy he,he,hn⟩
  have hL : (L.image (proj (t+1))).card ≤ (L.image (proj t)).card := by
    apply card_le_card_of_injOn (proj t)
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      rw [proj_proj (Nat.le_succ t)]
      exact mem_image_of_mem _ hv
    · intro x hx y hy he
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      rw [proj_proj (Nat.le_succ t),proj_proj (Nat.le_succ t)] at he
      exact by_contra fun h => (mem_filter.mp hv).2 ⟨u,hl.1 hu,he,h⟩
  have hc : ((X.image (proj (t+1))).card:ℝ) ≤
      (L.image (proj t)).card + (P:ℝ) * (R.image (proj t)).card := by
    have hh : X = L ∪ R := by ext x; simp [L,R]; tauto
    conv_lhs => rw [hh,image_union]
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add hL (image_step t R))
  have hn := size_pos (hX.image (proj (t+1)))
  by_cases h : ((X.image (proj (t+1))).card:ℝ) ≤ a * (L.image (proj t)).card
  · refine ⟨L,?_,hl,.inl h⟩
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀] at h
    simp at h
    simp [h] at hn
  have he : ((X.image (proj (t+1))).card:ℝ) ≤ a*b * (R.image (proj t)).card := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
    have h₀ : 0 ≤ a := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hc h₀
    have h₂ := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ a * (R.image (proj t)).card by positivity)
    linarith only [h,h₁,h₂]
  refine ⟨R,?_,hr,.inr ⟨hs,he⟩⟩
  by_contra h₀
  rw [not_nonempty_iff_eq_empty.mp h₀] at he
  simp at he
  simp [he] at hn

/-- Count a level by recording only splitting positions, while retaining
a witness subtree in which every vertex splits at each recorded position. -/
theorem prune (hX : X.Nonempty) (t : ℕ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hp : (P:ℝ) ≤ (a-1)*b) :
    ∃ Y : Finset (Level P m), Y.Nonempty ∧ Whole t Y X ∧
      ∃ T ⊆ range t, (∀ i ∈ T, Splits Y i) ∧
        ((X.image (proj t)).card:ℝ) ≤ a^t * b^T.card := by
  induction t generalizing X with
  | zero =>
    refine ⟨X,hX,⟨Subset.rfl,fun _ _ _ hy _ => hy⟩,∅,by simp,by simp,?_⟩
    simp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    simp
  | succ t ih =>
    obtain ⟨Z,hZ,hz,he⟩ := one_level hX t ha hp
    obtain ⟨Y,hY,hy,T,ht,hs,hc⟩ := ih hZ
    have hw : Whole (t+1) Y X := by
      refine ⟨hy.1.trans hz.1,fun x hx y hy' he => ?_⟩
      have hh := proj_mono (Nat.le_succ t) he
      exact hy.2 x hx y (hz.2 x (hy.1 hx) y hy' hh) hh
    refine ⟨Y,hY,hw,?_⟩
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rcases he with he | ⟨h,he⟩
    · refine ⟨T,ht.trans (range_mono (Nat.le_succ t)),hs,?_⟩
      exact (he.trans (mul_le_mul_of_nonneg_left hc ha'.le)).trans_eq (by rw [pow_succ]; ring)
    · refine ⟨insert t T,?_,?_,?_⟩
      · rw [range_add_one]
        exact insert_subset_insert _ ht
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact hy.splits le_rfl h
        · exact hs i hi
      · have ht' : t ∉ T := fun h => (Nat.lt_irrefl _) (mem_range.mp (ht h))
        rw [card_insert_of_notMem ht',pow_succ a,pow_succ b]
        exact (he.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)

end EvenPowerDigits.Dim
