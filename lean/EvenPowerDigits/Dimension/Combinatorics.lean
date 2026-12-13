import EvenPowerDigits.Dimension.BalogSzemeredi

namespace EvenPowerDigits.Dim

noncomputable section

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A B H : Finset G} {α β L M : ℝ} {r : ℕ}

/-- Lemma 5.4 with the edge set and its difference set written explicitly. -/
theorem neighborhood_edges (hH : H.Nonempty) (E : Finset (G × G))
    (hE : E ⊆ H ×ˢ H) (hs : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hβ : 0 < β) (he : β * H.card^2 ≤ E.card)
    (hm : ((E.image fun e => e.1-e.2).card:ℝ) ≤ M * H.card) :
    ∃ u ∈ H, ∃ V ⊆ H.filter (fun x => (x,u) ∈ E),
      β/3 * H.card ≤ (V.card:ℝ) ∧
      ((V-V).card:ℝ) ≤ 147456 * M^4 * β⁻¹^6 * V.card := by
  let R := fun x y => (x,y) ∈ E
  have hn : (∑ u ∈ H, ((nbr H R u).card:ℝ)) = E.card := by
    have hh : (H ×ˢ H).filter (· ∈ E) = E := by
      ext z
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hE h,h⟩⟩
    simp only [nbr,R,indicator_sum]
    rw [← sum_product' H H (fun x y => if (x,y) ∈ E then (1:ℝ) else 0)]
    simpa only [hh] using (indicator_sum (H ×ˢ H) (· ∈ E)).symm
  obtain ⟨u,hu,V,hV,hc,hd⟩ := neighborhood (R := R) hH hs hβ (he.trans_eq hn.symm)
    (fun x _ y _ h => mem_image.mpr ⟨(x,y),h,rfl⟩) hm
  refine ⟨u,hu,V,fun x hx => ?_,hc,hd⟩
  have hh := mem_filter.mp (hV hx)
  exact mem_filter.mpr ⟨hh.1,hs _ _ hh.2⟩

/-- Lemma 5.5 with C₀ = 32. The constants for both size bounds are
uniform over the group, the two sets and the ratio L. -/
theorem small_sumsets_power (hA : A.Nonempty) (hB : B.Nonempty)
    (hα : 0 < α) (ha : α ≤ 1) (he : α * A.card * B.card^2 ≤ energy A B)
    (hL : 1 ≤ L) (hl : (A.card:ℝ) ≤ L * B.card) (hr : 1 ≤ r) :
    ∃ X ⊆ A, ∃ U : Finset G,
      (α/32)^(32^r) * A.card ≤ (X.card:ℝ) ∧
      (α/32)^(32^r) * B.card ≤ (U.card:ℝ) ∧
      ((X+U).card:ℝ) ≤ (32/α)^(32^r) * L^(4/(r:ℝ)) * X.card := by
  have hp : 0 ≤ L := by linarith
  have ht := Real.one_le_rpow hL (show 0 ≤ (r:ℝ)⁻¹ by positivity)
  have hc := cost_upper hα ha hr
  have hc' : 0 < cost α r := lt_of_lt_of_le zero_lt_one (cost_ge hα ha r)
  have hh (n : ℕ) : (α/32)^(32^r) * n ≤ (n:ℝ) / cost α r := by
    rw [← inv_div,inv_pow,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc' hc
  obtain ⟨X,hx,U,hx',hu,hs⟩ := small_sumsets (r := r) hA hB hα ha he ht
    (by rwa [Real.rpow_inv_natCast_pow hp (by omega : r ≠ 0)])
  refine ⟨X,hx,U,(hh _).trans hx',(hh _).trans hu,hs.trans ?_⟩
  rw [← Real.rpow_mul_natCast hp,show (r:ℝ)⁻¹ * ↑(4:ℕ) = 4/(r:ℝ) by push_cast; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end
end EvenPowerDigits.Dim
