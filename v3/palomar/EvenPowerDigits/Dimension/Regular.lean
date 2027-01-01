module

public import EvenPowerDigits.Dimension.Pruning
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-!
The two forms of regularization in Lemma 5.8. Both forms are used in
Dimension.Paper. The alternate proof uses the one-digit pruning in Pruning.
-/

namespace EvenPowerDigits.Dim

open Finset Real
open scoped Classical

variable {p M t u d s L : ℕ} {X Y : Finset (Level p M)}

/-- Both properties are stated for every parent using any leaf below it.
When detail is requested, all parents with at least two children have the
same first position at which their children differ. -/
def Regular (X : Finset (Level p M)) (t u : ℕ) (detail : Bool) :=
  ∃ a r : ℕ, r < u-t ∧ ∀ x ∈ X,
    (2^a ≤ (lifts X t u x).card ∧ (lifts X t u x).card < 2 * 2^a) ∧
    (detail = true → 2 ≤ 2^a →
      (lifts X t (t+r) x).card = 1 ∧ 2 ≤ (lifts X t (t+r+1) x).card)

private def Changes (V : Finset (Level p M)) (t u r : ℕ) :=
  r < u-t ∧ 2 ≤ (V.image (proj (t+r+1))).card

private noncomputable def label (V : Finset (Level p M)) (t u : ℕ) (detail : Bool) :=
  (Nat.log 2 (V.image (proj u)).card,
    if h : detail = true ∧ ∃ r, Changes V t u r then Nat.find h.2 else 0)

private def labels (p d : ℕ) (detail : Bool) : Finset (ℕ × ℕ) :=
  range (Nat.log 2 (p^d)+1) ×ˢ range (if detail then d else 1)

variable [NeZero p] {detail : Bool}

private theorem label_mem (h : t < u) (hd : u-t ≤ d) (x : Level p M) :
    label (slice X t x) t u detail ∈ labels p d detail := by
  rw [labels,mem_product,mem_range,mem_range]
  refine ⟨Nat.lt_succ_iff.mpr (Nat.log_mono_right (b := 2) ((lifts_card h.le X x).trans
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _)) hd))),?_⟩
  simp only [label]
  split
  · rename_i h'
    rw [if_pos h'.1]
    exact lt_of_lt_of_le (Nat.find_spec h'.2).1 hd
  split <;> omega

omit [NeZero p] in
private theorem label_regular (h : t < u) (hX : X.Nonempty) (a r : ℕ)
    (hh : ∀ x ∈ X, label (slice X t x) t u detail = (a,r)) :
    Regular X t u detail := by
  have hr (x) (hx : x ∈ X) :
      (if h : detail = true ∧ ∃ k, Changes (slice X t x) t u k then Nat.find h.2 else 0) = r :=
    congrArg Prod.snd (hh x hx)
  refine ⟨a,r,?_,fun x hx => ?_⟩
  · obtain ⟨z,hz⟩ := hX
    rw [← hr z hz]
    split
    · rename_i hv
      exact (Nat.find_spec hv.2).1
    omega
  have ha : Nat.log 2 (lifts X t u x).card = a := congrArg Prod.fst (hh x hx)
  have hlo : 2^a ≤ (lifts X t u x).card := by
    rw [← ha]
    exact Nat.pow_log_le_self _ (card_pos.mpr (lifts_nonempty hx _ _)).ne'
  refine ⟨⟨hlo,?_⟩,fun ht h₂ => ?_⟩
  · rw [← ha,← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hv : detail = true ∧ ∃ k, Changes (slice X t x) t u k := by
    refine ⟨ht,u-t-1,by omega,?_⟩
    rw [show t+(u-t-1)+1 = u by omega]
    exact h₂.trans hlo
  have he := hr x hx
  rw [dif_pos hv] at he
  have hc : Changes (slice X t x) t u r := he ▸ Nat.find_spec hv.2
  refine ⟨le_antisymm ?_ (card_pos.mpr (lifts_nonempty hx _ _)),hc.2⟩
  by_cases h₀ : r = 0
  · rw [h₀,add_zero]
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨a,_,ha,rfl⟩ := mem_lifts.mp hy
    obtain ⟨b,_,hb,rfl⟩ := mem_lifts.mp hz
    exact ha.trans hb.symm
  by_contra! hle
  apply Nat.find_min hv.2 (show r-1 < Nat.find hv.2 by omega)
  refine ⟨by have := hc.1; omega,?_⟩
  rw [show t+(r-1)+1 = t+r by omega]
  exact hle

private theorem regular_level (hX : X.Nonempty) (h : t < u) (hd : u-t ≤ d)
    (detail : Bool) :
    ∃ Y : Finset (Level p M), Y.Nonempty ∧ Whole t Y X ∧ Regular Y t u detail ∧
      X.card ≤ (labels p d detail).card * Y.card := by
  let f := fun x => label (slice X t x) t u detail
  let T := labels p d detail
  have hm (x) (_ : x ∈ X) : f x ∈ T := label_mem h hd x
  have hn : T.Nonempty := by obtain ⟨x,hx⟩ := hX; exact ⟨_,hm x hx⟩
  obtain ⟨⟨a,r⟩,_,hh⟩ := exists_max_image T (fun i => (X.filter fun x => f x = i).card) hn
  let Y := X.filter fun x => f x = (a,r)
  have hc : X.card ≤ T.card * Y.card := by
    have he := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at he
    rw [← he,← smul_eq_mul,← sum_const]
    exact sum_le_sum hh
  have hY : Y.Nonempty := by
    by_contra! hy
    rw [hy,card_empty,mul_zero] at hc
    exact (card_pos.mpr hX).not_ge hc
  have hw : Whole t Y X := by
    refine ⟨filter_subset _ _,fun x hx y hy he => mem_filter.mpr ⟨hy,?_⟩⟩
    unfold f
    rw [slice_same he]
    exact (mem_filter.mp hx).2
  refine ⟨Y,hY,hw,label_regular h hY a r ?_,hc⟩
  intro x hx
  rw [hw.slice le_rfl hx]
  exact (mem_filter.mp hx).2

theorem Regular.restrict (h : Regular X t u detail) {v : ℕ} (ht : v ≤ t)
    (hw : Whole v Y X) : Regular Y t u detail := by
  obtain ⟨a,r,hr,ha⟩ := h
  refine ⟨a,r,hr,fun x hx => ?_⟩
  simp only [hw.lifts ht hx]
  exact ha x (hw.1 hx)

private theorem regularize (hX : X.Nonempty) (levels : ℕ → ℕ)
    (h : ∀ i < L, levels i < levels (i+1) ∧ levels (i+1)-levels i ≤ d)
    (detail : Bool) {C : ℝ} (hc : 0 < C) (hcost : ((labels p d detail).card:ℝ) ≤ C) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card / C^L ≤ (Y.card:ℝ) ∧
      ∀ i < L, Regular Y (levels i) (levels (i+1)) detail := by
  induction L generalizing levels with
  | zero => exact ⟨X,Subset.rfl,hX,by simp,by simp⟩
  | succ L ih =>
    obtain ⟨Z,hzx,hz,hl,hR⟩ := ih (fun i => levels (i+1)) (fun i hi =>
      h _ (Nat.succ_lt_succ hi))
    obtain ⟨ht,hd⟩ := h 0 (Nat.succ_pos _)
    obtain ⟨Y,hy,hw,hr,hc'⟩ := regular_level hz ht hd detail
    refine ⟨Y,hw.1.trans hzx,hy,?_,?_⟩
    · rw [pow_succ,← div_div, div_le_iff₀' hc]
      refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)))
      exact_mod_cast hc'
    intro i hi
    cases i with
    | zero => exact hr
    | succ i =>
      have hm (j : ℕ) (hj : j ≤ L+1) : levels 0 ≤ levels j := by
        induction j with
        | zero => exact le_rfl
        | succ j ih => exact (ih (by omega)).trans (h j hj).1.le
      exact (hR i (by omega)).restrict (hm _ hi.le) hw

omit [NeZero p] in
private theorem log_bound (hp : 2 ≤ p) (d : ℕ) :
    1 ≤ logb 2 p ∧ (Nat.log 2 (p^d):ℝ) ≤ d * logb 2 p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hh : logb 2 2 = 1 := by rw [logb,div_self (log_pos (by norm_num)).ne']
  have hv : (0:ℝ) < p := by linarith
  refine ⟨hh.symm.le.trans ((logb_le_logb (by norm_num) (by norm_num) hv).mpr hp'),?_⟩
  have h : (2:ℝ)^(Nat.log 2 (p^d)) ≤ (p:ℝ)^d := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : p ≠ 0))
  have hl := (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mpr h
  rwa [logb_pow,logb_pow,hh,mul_one] at hl

/-- Lemma 5.8, arbitrary level spacing at most 2s. -/
theorem regular_tree (hp : 2 ≤ p) (hs : 1 ≤ s) (hX : X.Nonempty) (levels : ℕ → ℕ)
    (h : ∀ i < L, levels i < levels (i+1) ∧ levels (i+1)-levels i ≤ 2*s) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card / (3*s*logb 2 p)^L ≤ (Y.card:ℝ) ∧
      ∀ i < L, Regular Y (levels i) (levels (i+1)) false := by
  obtain ⟨hl,hh⟩ := log_bound hp (2*s)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < logb 2 p := by linarith
  apply regularize hX levels h false (by positivity)
  simp only [labels,card_product,card_range,Bool.false_eq_true,if_false,mul_one,
    Nat.cast_add,Nat.cast_one]
  push_cast at hh
  linarith only [hh,one_le_mul_of_one_le_of_one_le hs' hl]

/-- Lemma 5.8, equal blocks with the common first differing position.
Also works on the complete blocks if the final block is shorter. -/
theorem regular_blocks (hp : 2 ≤ p) (hs : 1 ≤ s) (hX : X.Nonempty) :
    ∃ Y ⊆ X, Y.Nonempty ∧ X.card / (2*(s:ℝ)^2*logb 2 p)^(M/s) ≤ (Y.card:ℝ) ∧
      ∀ i < M/s, Regular Y (i*s) ((i+1)*s) true := by
  obtain ⟨hl,hh⟩ := log_bound hp s
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < logb 2 p := by linarith
  have h (i : ℕ) (_ : i < M/s) : i*s < (i+1)*s ∧ (i+1)*s-i*s ≤ s := by
    rw [add_mul,one_mul]
    omega
  apply regularize hX (fun i => i*s) h true (by positivity)
  simp only [labels,card_product,card_range,if_true,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h₀ : (Nat.log 2 (p^s):ℝ) + 1 ≤ 2*s*logb 2 p := by
    linarith only [hh,one_le_mul_of_one_le_of_one_le hs' hl]
  exact (mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg s)).trans_eq (by ring)

end EvenPowerDigits.Dim
