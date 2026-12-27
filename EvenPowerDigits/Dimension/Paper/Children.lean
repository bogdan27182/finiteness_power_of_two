module

public import EvenPowerDigits.Dimension.Regular
public import EvenPowerDigits.Dimension.Intervals

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {p M t u L s : ℕ} [NeZero p] {X Y : Finset (Level p M)}

def nodes (X : Finset (Level p M)) (t : ℕ) := X.image (proj t)

omit [NeZero p] in
@[simp] theorem mem_nodes {a : Level p t} : a ∈ nodes X t ↔ ∃ z ∈ X, proj t z = a :=
  mem_image

omit [NeZero p] in
theorem root (hX : X.Nonempty) (h : t = 0) : (nodes X t).card = 1 := by
  subst t
  refine card_eq_one.mpr ⟨0,?_⟩
  ext a
  simp [show ∃ x, x ∈ X from hX, eq_comm]

theorem leaves (X : Finset (Level p M)) (h : t = M) : (nodes X t).card = X.card := by
  subst t
  simpa [nodes] using card_image_of_injective X (f := proj M) (by intro a b; simp)

theorem nodes_children (X : Finset (Level p M)) (htu : t ≤ u) (x : Level p M) :
    (nodes X u).filter (fun z => proj t z = proj t x) = lifts X t u x := by
  ext z
  rw [mem_filter,mem_nodes,mem_lifts]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,hp⟩
    exact ⟨a,ha,(proj_proj htu _).symm.trans hp,rfl⟩
  rintro ⟨a,ha,hx,rfl⟩
  exact ⟨⟨a,ha,rfl⟩,(proj_proj htu _).trans hx⟩

theorem nodes_sum (X : Finset (Level p M)) (htu : t ≤ u) :
    ((nodes X u).card:ℝ) = ∑ a ∈ nodes X t,
      (((nodes X u).filter (fun z => proj t z = a)).card:ℝ) := by
  have hh (z) (hz : z ∈ nodes X u) : proj t z ∈ nodes X t := by
    obtain ⟨x,hx,rfl⟩ := mem_nodes.mp hz
    exact mem_nodes.mpr ⟨x,hx,(proj_proj htu _).symm⟩
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]

theorem step_upper {D : ℝ} (htu : t ≤ u) (h : ∀ x ∈ X, ((lifts X t u x).card:ℝ) ≤ D) :
    ((nodes X u).card:ℝ) ≤ (nodes X t).card * D := by
  rw [nodes_sum X htu,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨x,hx,rfl⟩ := mem_nodes.mp ha
  rw [nodes_children X htu]
  exact h x hx

theorem step_lower {D : ℝ} (htu : t ≤ u) (h : ∀ x ∈ X, D ≤ ((lifts X t u x).card:ℝ)) :
    (nodes X t).card * D ≤ ((nodes X u).card:ℝ) := by
  rw [nodes_sum X htu,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨x,hx,rfl⟩ := mem_nodes.mp ha
  rw [nodes_children X htu]
  exact h x hx

variable {l : ℕ → ℕ} {D : ℕ → ℝ}

theorem count_upper (hX : X.Nonempty) (h₀ : l 0 = 0) (hL : l L = M)
    (hl : ∀ j < L, l j ≤ l (j+1)) (hD : ∀ j < L, 0 ≤ D j)
    (h : ∀ j < L, ∀ x ∈ X, ((lifts X (l j) (l (j+1)) x).card:ℝ) ≤ D j) :
    (X.card:ℝ) ≤ ∏ j ∈ range L, D j := by
  have aux (n : ℕ) (hn : n ≤ L) :
      ((nodes X (l n)).card:ℝ) ≤ ∏ j ∈ range n, D j := by
    induction n with
    | zero => rw [root hX h₀,Nat.cast_one,range_zero,prod_empty]
    | succ n ih =>
      rw [prod_range_succ]
      exact (step_upper (hl _ hn) (h _ hn)).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (hD _ hn))
  simpa only [leaves X hL] using aux L le_rfl

theorem count_lower (hX : X.Nonempty) (h₀ : l 0 = 0) (hL : l L = M)
    (hl : ∀ j < L, l j ≤ l (j+1)) (hD : ∀ j < L, 0 ≤ D j)
    (h : ∀ j < L, ∀ x ∈ X, D j ≤ ((lifts X (l j) (l (j+1)) x).card:ℝ)) :
    ∏ j ∈ range L, D j ≤ (X.card:ℝ) := by
  have aux (n : ℕ) (hn : n ≤ L) :
      ∏ j ∈ range n, D j ≤ ((nodes X (l n)).card:ℝ) := by
    induction n with
    | zero => rw [root hX h₀,Nat.cast_one,range_zero,prod_empty]
    | succ n ih =>
      rw [prod_range_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (hD _ hn)).trans (step_lower (hl _ hn) (h _ hn))
  simpa only [leaves X hL] using aux L le_rfl

/-- The gap estimate, with the other summands fixed. -/
theorem translated (ht : t ≤ M) (hu : u ≤ M) {a b : Level p M} (hb : b ∈ Y) :
    (lifts X t u a).card ≤ (lifts (X+Y) t u (a+b)).card := by
  have hh : proj u b ∈ lifts Y t u b := mem_lifts.mpr ⟨b,hb,rfl,rfl⟩
  have hs : lifts X t u a + {proj u b} ⊆ lifts (X+Y) t u (a+b) :=
    (add_subset_add Subset.rfl (singleton_subset_iff.mpr hh)).trans (lifts_add ht hu a b)
  simpa only [card_add_singleton] using card_le_card hs

/-- Each selected interval fills all p^s lifts. -/
theorem all_choices (hp : p.Prime) (hs : 1 ≤ s) (ht : t+s ≤ M)
    (hb : Splits Y t) : Filled (X + p^s • Y) t (t+s) (p^s) := by
  have aux (k : ℕ) : Filled (X + k • Y) t (t+s) (min (p^s) (k+1)) := by
    induction k with
    | zero =>
      intro a ha
      exact le_trans (min_le_right _ _) (card_pos.mpr (lifts_nonempty ha _ _))
    | succ k ih =>
      rw [succ_nsmul,← add_assoc]
      intro z hz
      obtain ⟨a,ha,x,hx,rfl⟩ := mem_add.mp hz
      obtain ⟨y,hy,hxy,hd⟩ := hb x hx
      have hy' : proj (t+s) y ∈ lifts Y t (t+s) x := mem_lifts.mpr ⟨y,hy,hxy,rfl⟩
      have hx' : proj (t+s) x ∈ lifts Y t (t+s) x := mem_lifts.mpr ⟨x,hx,rfl,rfl⟩
      have hd' : proj (t+1) (y-x) ≠ 0 := by
        rw [proj_sub (by omega)]
        exact sub_ne_zero.mpr hd
      have hor := order_lower hp (show p = p^1 by simp) hs _ hd'
      rw [proj_sub ht,← pow_succ',Nat.sub_add_cancel hs] at hor
      have hh := one_more (lifts_nonempty ha t (t+s)) hy' hx' hor
      have hl := ih a ha
      exact (le_trans (by omega) hh).trans (card_le_card (lifts_add (by omega) ht a x))
  simpa only [min_eq_left (Nat.le_succ (p^s))] using aux (p^s)

end
end EvenPowerDigits.Dim.Paper
