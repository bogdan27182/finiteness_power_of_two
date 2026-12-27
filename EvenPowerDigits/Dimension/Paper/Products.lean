module

public import EvenPowerDigits.Dimension.Paper.Indices

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {p M s L : ℕ} [NeZero p] {l : ℕ → ℕ} {J : Finset ℕ}
    {X H : Finset (Level p M)} {R : ℕ → ℝ}

/-- The retained branching numbers of the second regularization. -/
structure Branches (X : Finset (Level p M)) (L : ℕ) (l : ℕ → ℕ) (R : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < R i
  children : ∀ i < L, ∀ x ∈ X,
    R i ≤ (lifts X (l i) (l (i+1)) x).card ∧
    ((lifts X (l i) (l (i+1)) x).card:ℝ) < 2 * R i

omit [NeZero p] in
theorem branches (hr : ∀ i < L, Regular X (l i) (l (i+1)) false) :
    ∃ R, Branches X L l R := by
  choose! a r h using hr
  refine ⟨fun i => (2:ℝ)^a i,fun _ => by positivity,?_⟩
  intro i hi x hx
  exact_mod_cast ((h i hi).2 x hx).1

theorem upper_product (hX : X.Nonempty) (h : Partition M s J L l) (hr : Branches X L l R) :
    (X.card:ℝ) ≤ 2^L * (∏ i ∈ chosen L l J, R i) * ∏ i ∈ gaps L l J, R i := by
  have hh := count_upper (D := fun i => 2 * R i) hX h.start h.stop
    (fun i hi => (h.step _ hi).1.le)
    (fun i _ => mul_nonneg (by norm_num) (hr.pos i).le)
    (fun i hi x hx => (hr.children i hi x hx).2.le)
  unfold chosen gaps
  rw [mul_assoc,prod_filter_mul_prod_filter_not]
  simpa only [prod_mul_distrib,prod_const,card_range] using hh

theorem lower_product (hp : p.Prime) (hs : 1 ≤ s) (hX : X.Nonempty) (hH : H.Nonempty)
    (h : Partition M s J L l) (hr : Branches X L l R) (hj : ∀ x ∈ J, Splits H x) :
    (p:ℝ)^(s*J.card) * (∏ i ∈ gaps L l J, R i) ≤ ((X+p^s • H).card:ℝ) := by
  let D := fun i => if l i ∈ J then (p:ℝ)^s else R i
  have hd : ∏ i ∈ range L, D i = (p:ℝ)^(s*J.card) * (∏ i ∈ gaps L l J, R i) := by
    unfold D
    rw [prod_ite,prod_const,show ((range L).filter fun i => l i ∈ J).card = J.card
      from h.size,pow_mul]
    rfl
  rw [← hd]
  refine count_lower (hX.add hH.nsmul) h.start h.stop
    (fun i hi => (h.step _ hi).1.le) ?_ ?_
  · intro i _
    unfold D
    split
    · positivity
    exact (hr.pos i).le
  intro i hi z hz
  have ht := h.bound hi
  by_cases hx : l i ∈ J
  · have hl := h.length hi hx
    rw [show D i = (p:ℝ)^s from if_pos hx,hl]
    rw [hl] at ht
    exact_mod_cast all_choices hp hs ht (hj _ hx) z hz
  rw [show D i = R i from if_neg hx]
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  exact (hr.children i hi a ha).1.trans (Nat.cast_le.mpr (translated (h.bound hi.le) ht hb))

/-- The selected factors remaining after cancellation in the two product bounds. -/
theorem full (hp : p.Prime) (hs : 1 ≤ s) (hX : X.Nonempty) (hH : H.Nonempty)
    (h : Partition M s J L l) (hr : Branches X L l R) (hj : ∀ x ∈ J, Splits H x)
    {ε : ℝ} (hL : (2:ℝ)^L ≤ (p:ℝ)^(ε*M/2))
    (hu : ((X+p^s • H).card:ℝ) ≤ (p:ℝ)^(5*ε*M/2) * X.card) :
    (p:ℝ)^((s:ℝ)*J.card-3*ε*M) ≤ ∏ i ∈ chosen L l J, R i := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ := (lower_product hp hs hX hH h hr hj).trans hu
  have h₂ := upper_product hX h hr
  have h₃ : 0 < ∏ i ∈ gaps L l J, R i := prod_pos fun i _ => hr.pos i
  have h₄ : 0 < ∏ i ∈ chosen L l J, R i := prod_pos fun i _ => hr.pos i
  rw [rpow_sub hp',div_le_iff₀ (by positivity),← Nat.cast_mul,rpow_natCast]
  apply le_of_mul_le_mul_right _ h₃
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  rw [show 3*ε*(M:ℝ) = 5*ε*M/2+ε*M/2 by ring,rpow_add hp']
  calc
    _ ≤ (p:ℝ)^(5*ε*M/2) * ((p:ℝ)^(ε*M/2) *
        (∏ i ∈ chosen L l J, R i) * ∏ i ∈ gaps L l J, R i) := by gcongr
    _ = _ := by ring

end
end EvenPowerDigits.Dim.Paper
