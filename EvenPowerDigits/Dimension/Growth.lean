module

public import EvenPowerDigits.Dimension.Intervals

@[expose] public section


/-! Growth from filled intervals. Instead of making the first tree regular
and then choosing a light leaf, we sum the child inequalities with their
full residue masses. The argument works for every subset of heavy leaves. -/

namespace EvenPowerDigits.Dim

open Finset Real
open scoped Pointwise

variable {P m t u s : ℕ} [NeZero P] {X Y : Finset (Level P m)}

noncomputable def countAt (X : Finset (Level P m)) (t : ℕ) (z : Level P t) : ℝ :=
  (X.filter fun x => proj t x = z).card

omit [NeZero P] in
theorem countAt_nonneg (X : Finset (Level P m)) (t : ℕ) (z : Level P t) :
    0 ≤ countAt X t z := by unfold countAt; positivity

theorem count_children (h : t ≤ u) (X : Finset (Level P m)) (x : Level P m) :
    ∑ z ∈ lifts X t u x, countAt X u z = countAt X t (proj t x) := by
  have he (y) (hy : y ∈ X) :
      proj u y ∈ lifts X t u x ↔ proj t y = proj t x := by
    constructor
    · intro hy'
      obtain ⟨z,_,hz,he⟩ := mem_lifts.mp hy'
      exact (proj_mono h he).symm.trans hz
    · exact fun hz => mem_lifts.mpr ⟨y,hy,hz,rfl⟩
  have hh := sum_fiberwise_eq_sum_filter X (lifts X t u x) (proj u) (fun _ => (1:ℝ))
  rw [filter_congr he] at hh
  simpa [countAt] using hh

theorem count_translate (h : t ≤ u) (hu : u ≤ m) {a b : Level P m} (hb : b ∈ Y) :
    ∑ z ∈ lifts X t u a, countAt (X+Y) u (z+proj u b) ≤
      countAt (X+Y) t (proj t (a+b)) := by
  rw [← count_children h]
  let f := fun z => z + proj u b
  have he : (lifts X t u a).image f ⊆ lifts (X+Y) t u (a+b) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact lifts_add (h.trans hu) hu a b (add_mem_add hz (mem_lifts.mpr ⟨b,hb,rfl,rfl⟩))
  have hs := subset_sum_le he (countAt_nonneg (X+Y) u)
  rw [sum_image (by intro x _ y _ he; exact add_right_cancel he)] at hs
  exact hs

/-- The constants v and d are growth rates per level, in natural logarithms.
The cost C is paid only on gaps between selected intervals. -/
structure TreeBounds (P : ℕ) [NeZero P] (W : (t : ℕ) → Level P t → ℝ)
    (v d C : ℝ) : Prop where
  nonneg : ∀ t z, 0 ≤ W t z
  root : W 0 0 = 1
  gap : ∀ t u, t ≤ u → ∀ z, W u z ≤ W t (proj t z) * exp (C+v*(u-t:ℝ))
  mass : ∀ t u, t ≤ u → ∀ z, ∑ y : Level P u with proj t y = z, W u y ≤
    W t z * exp (d*(u-t:ℝ))

variable {W : (i : ℕ) → Level P i → ℝ} {v d C L : ℝ}

/-- The lower bound for descendants of a sumset node. -/
def Growth (W : (i : ℕ) → Level P i → ℝ) (X Y : Finset (Level P m)) (t : ℕ) (L : ℝ) :=
  ∀ a ∈ X, ∀ b ∈ Y, exp L * countAt X t (proj t a) ≤
    W t (proj t a) * countAt (X+Y) t (proj t (a+b))

theorem Growth.gap (hw : TreeBounds P W v d C) (h : Growth W X Y u L)
    (ht : t ≤ u) (hu : u ≤ m) :
    Growth W X Y t (L - (C+v*(u-t:ℝ))) := by
  intro a _ b hb
  let c := C+v*(u-t:ℝ)
  rw [exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _), ← count_children ht, mul_sum]
  have h₀ := hw.nonneg t (proj t a)
  have hc := count_translate (X := X) (a := a) ht hu hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc h₀)
    (exp_pos _).le)
  rw [mul_right_comm _ (∑ z ∈ _, _),mul_assoc, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨x,hx,he,rfl⟩ := mem_lifts.mp hz
  have hh := h x hx b hb
  rw [proj_add hu] at hh
  have hh' := hw.gap t u ht (proj u x)
  rw [proj_proj ht,he] at hh'
  exact hh.trans (mul_le_mul_of_nonneg_right hh' (countAt_nonneg _ _ _))

theorem Growth.filled (hw : TreeBounds P W v d C) (h : Growth W X Y (t+s) L)
    (ht : t+s ≤ m) (hs : 1 ≤ s) (hf : Filled Y t (t+s) (P^(s-1))) :
    Growth W X Y t (L+s*(log P-d)-log P) := by
  intro a _ b hb
  let u := t+s
  let N := countAt (X+Y) t (proj t (a+b))
  have hn : 0 ≤ N := countAt_nonneg _ _ _
  have hu : t ≤ u := by unfold u; omega
  have he (x) (hx : x ∈ X) (hxa : proj t x = proj t a) :
      ((P:ℝ)^(s-1) * exp L) * countAt X u (proj u x) ≤ W u (proj u x) * N := by
    have hc : ∑ z ∈ lifts Y t u b, countAt (X+Y) u (z+proj u x) ≤ N := by
      have hh := count_translate (X := Y) (a := b) hu ht hx
      rw [add_comm Y X, add_comm b x, proj_add (hu.trans ht),hxa,
        ← proj_add (hu.trans ht)] at hh
      exact hh
    have h₀ := hw.nonneg u (proj u x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc h₀)
    rw [mul_sum, mul_assoc]
    have hcard : (P:ℝ)^(s-1) ≤ (lifts Y t u b).card := by exact_mod_cast hf b hb
    refine le_trans (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (exp_pos _).le (countAt_nonneg _ _ _))) ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨y,hy,_,rfl⟩ := mem_lifts.mp hz
    have hy' := h x hx y hy
    rw [add_comm (proj u y),← proj_add ht]
    exact hy'
  have hm : ∑ z ∈ lifts X t u a, W u z ≤ W t (proj t a) * exp (d*s) := by
    have hh := hw.mass t u hu (proj t a)
    rw [show (u:ℝ)-t = s by unfold u; push_cast; ring] at hh
    refine (subset_sum_le ?_ (hw.nonneg u)).trans hh
    intro z hz
    obtain ⟨x,_,hx,rfl⟩ := mem_lifts.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(proj_proj hu _).trans hx⟩
  have hl : exp (L+s*(log P-d)-log P) = (P:ℝ)^(s-1) * exp L / exp (d*s) := by
    have hp : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [show L+s*(log P-d)-log P = ((s-1:ℕ):ℝ)*log P + L - d*s by
      rw [Nat.cast_sub hs]; push_cast; ring,exp_sub,exp_add,exp_nat_mul,exp_log hp]
  rw [hl,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),mul_right_comm (W t _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hn)
  rw [← count_children hu (X := X) (x := a),mul_sum,sum_mul]
  apply sum_le_sum
  intro z hz
  obtain ⟨x,hx,hxa,rfl⟩ := mem_lifts.mp hz
  exact he x hx hxa

theorem Growth.leaf (h : ∀ a ∈ X, exp L ≤ W m a) : Growth W X Y m L := by
  intro a ha b hb
  have he : countAt X m (proj m a) = 1 := by
    rw [countAt,show (X.filter fun x => proj m x = proj m a) = {a} by
      ext x; simp; exact fun h => h ▸ ha]
    simp
  have hh : 1 ≤ countAt (X+Y) m (proj m (a+b)) := by
    unfold countAt
    exact_mod_cast card_pos.mpr (show (slice (X+Y) m (a+b)).Nonempty from
      ⟨a+b,center_mem (add_mem_add ha hb) m⟩)
  rw [he,proj_self]
  exact mul_le_mul (h a ha) hh zero_le_one ((exp_pos _).le.trans (h a ha))

theorem Growth.all (hw : TreeBounds P W v d C) (h : ∀ a ∈ X, exp L ≤ W m a)
    (hs : 1 ≤ s) {J : Finset ℕ} (hj : Intervals m t s J) (ht : t ≤ m)
    (hf : ∀ i ∈ J, Filled Y i (i+s) (P^(s-1))) :
    Growth W X Y t (L - (C+v*(m-t:ℝ)) + J.card*(s*(v+log P-d)-log P-C)) := by
  induction J using Finset.strongInductionOn generalizing t with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|hn
    · simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      exact (Growth.leaf h).gap hw ht le_rfl
    let i := J.min' hn
    have hi : i ∈ J := min'_mem J hn
    have h₀ := ih (J.erase i) (erase_ssubset hi) (hj.rest hn) (hj.upper _ hi)
      (fun a ha => hf a (mem_of_mem_erase ha))
    have h₁ := h₀.filled hw (hj.upper _ hi) hs (hf i hi)
    have h₂ := h₁.gap hw (hj.lower _ hi) (by have := hj.upper _ hi; omega)
    rw [show J.min' hn = i from rfl,card_erase_of_mem hi,
      Nat.cast_sub (show 1 ≤ J.card from card_pos.mpr hn)] at h₂
    push_cast at h₂
    convert h₂ using 1
    ring

theorem sumset_lower (hw : TreeBounds P W v d C) (h : ∀ a ∈ X, exp L ≤ W m a)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hs : 1 ≤ s) {J : Finset ℕ}
    (hj : Intervals m 0 s J) (hf : ∀ i ∈ J, Filled Y i (i+s) (P^(s-1))) :
    exp (L - (C+v*m) + J.card*(s*(v+log P-d)-log P-C)) * X.card ≤
      ((X+Y).card:ℝ) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  simpa [countAt,hw.root] using (Growth.all hw h hs hj (Nat.zero_le m) hf x hx y hy)

end EvenPowerDigits.Dim
