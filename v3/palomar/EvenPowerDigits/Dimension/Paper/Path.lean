module

public import EvenPowerDigits.Dimension.Paper.Gap

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) (n : ℕ) {ε : ℝ} {M s L L₀ m t u : ℕ} {l : ℕ → ℕ}
    {J : Finset ℕ} {X : Finset (Level S.p M)} {R : ℕ → ℝ}

theorem least_child (h : t ≤ u) {x : Level S.p M} (hx : x ∈ X)
    {r : ℝ} (hr : 0 < r) (hc : r ≤ (lifts X t u x).card) :
    ∃ y ∈ X, proj t y = proj t x ∧
      tail S n u (proj u y) ≤ tail S n t (proj t x) * r⁻¹ := by
  let A := lifts X t u x
  have ha : A ⊆ univ.filter (fun z : Level S.p u => proj t z = proj t x) := by
    intro z hz
    obtain ⟨y,_,he,rfl⟩ := mem_lifts.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(proj_proj h _).trans he⟩
  have hb : ∑ z ∈ A, tail S n u z ≤ tail S n t (proj t x) :=
    (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => tail_nonneg S n u _)).trans_eq
      (tail_refine S n h _)
  obtain ⟨z,hz,hmin⟩ := A.exists_min_image (tail S n u) (lifts_nonempty hx _ _)
  obtain ⟨y,hy,he,rfl⟩ := mem_lifts.mp hz
  refine ⟨y,hy,he,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀' hr]
  refine (mul_le_mul_of_nonneg_right hc (tail_nonneg S n u _)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum hmin).trans hb

theorem path {D : ℕ → ℝ} (h : Partition M s J L l) (hX : X.Nonempty)
    (hD : ∀ i < L, 0 ≤ D i)
    (step : ∀ i < L, ∀ x ∈ X, ∃ y ∈ X, proj (l i) y = proj (l i) x ∧
      tail S n (l (i+1)) (proj (l (i+1)) y) ≤ tail S n (l i) (proj (l i) x) * D i) :
    ∃ x ∈ X, tail S n M x ≤ ∏ i ∈ range L, D i := by
  have aux (k : ℕ) (hk : k ≤ L) :
      ∃ x ∈ X, tail S n (l k) (proj (l k) x) ≤ ∏ i ∈ range k, D i := by
    induction k with
    | zero =>
      obtain ⟨x,hx⟩ := hX
      refine ⟨x,hx,?_⟩
      rw [h.start,tail,S.mass_zero,range_zero,prod_empty]
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih (by omega)
      obtain ⟨y,hy,_,hc⟩ := step k hk x hx
      rw [prod_range_succ]
      exact ⟨y,hy,hc.trans (mul_le_mul_of_nonneg_right he (hD k hk))⟩
  obtain ⟨x,hx,he⟩ := aux L le_rfl
  rw [h.stop,proj_self] at he
  exact ⟨x,hx,he⟩

theorem path_product (hX : X.Nonempty) (h : Partition M s J L l)
    (hr : Branches X L l R) (hε : 0 < ε) (hs : L₀+S.e ≤ s) (hd : Decay S ε L₀) :
    ∃ x ∈ X, tail S n M x ≤
      (∏ i ∈ chosen L l J, R i)⁻¹ *
        ∏ i ∈ gaps L l J, (S.p:ℝ)^loss S ε s L₀ (l i) (l (i+1)) := by
  let D := fun i => if l i ∈ J then (R i)⁻¹ else (S.p:ℝ)^loss S ε s L₀ (l i) (l (i+1))
  have he : ∏ i ∈ range L, D i =
      (∏ i ∈ chosen L l J, R i)⁻¹ *
        ∏ i ∈ gaps L l J, (S.p:ℝ)^loss S ε s L₀ (l i) (l (i+1)) := by
    unfold D
    rw [prod_ite,prod_inv_distrib]
    rfl
  rw [← he]
  refine path S n h hX (fun i _ => by have := hr.pos i; unfold D; split <;> positivity) ?_
  intro i hi x hx
  have hl := (h.step _ hi).1.le
  unfold D
  split
  · exact least_child S n hl hx (hr.pos i) (hr.children _ hi _ hx).1
  refine ⟨x,hx,rfl,?_⟩
  simpa only [proj_proj hl] using gap_bound S hε hs hd n hl (proj (l (i+1)) x)

/-- The upper estimate for the mass of a leaf in the regularized set. -/
theorem leaf (hX : X.Nonempty) (h : Partition M s J L l)
    (hr : Branches X L l R) (hε : 0 < ε) (hs : L₀+S.e ≤ s) (hd : Decay S ε L₀)
    (ha : ∀ i ≤ L, l i ∈ cuts m s J) (hc : 2*J.card ≤ m)
    (hm : m*s = M) (hL : L ≤ 2*m) (hs' : (L₀:ℝ)+4*S.e ≤ ε*s)
    (hf : (S.p:ℝ)^((s:ℝ)*J.card-3*ε*M) ≤ ∏ i ∈ chosen L l J, R i) :
    ∃ x ∈ X, tail S n M x ≤ (S.p:ℝ)^(-S.σ*M-(1-S.σ)*(s*J.card)+5*ε*M) := by
  obtain ⟨x,hx,he⟩ := path_product S n hX h hr hε hs hd
  have hp := zero_lt_one.trans S.prime_gt
  have hg := gaps_total S h ha hc hm hL hε hs'
  refine ⟨x,hx,he.trans ?_⟩
  have h₁ := inv_anti₀ (rpow_pos_of_pos hp _) hf
  refine (mul_le_mul h₁ hg (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_neg hp.le,← rpow_add hp]
  congr 1
  ring

end
end EvenPowerDigits.Dim.Paper
