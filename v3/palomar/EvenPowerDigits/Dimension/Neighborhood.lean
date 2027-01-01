module

public import EvenPowerDigits.Dimension.Counting

@[expose] public section


/-! A dense graph contains a large set of vertices in one neighbourhood
with many short walks between any two of them (Lemma 5.4). -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {G : Type*} {H : Finset G} {R : G → G → Prop}
    [DecidableRel R] {β γ : ℝ}

def nbr (H : Finset G) (R : G → G → Prop) [DecidableRel R] (x : G) :=
  H.filter fun z => R x z

def common (H : Finset G) (R : G → G → Prop) [DecidableRel R] (x y : G) :=
  H.filter fun z => R x z ∧ R y z

private noncomputable def badPartners (H : Finset G) (R : G → G → Prop) [DecidableRel R]
    (γ : ℝ) (U : Finset G) (x : G) :=
  U.filter fun y => ((common H R x y).card : ℝ) < γ * H.card

private noncomputable def badCount (H : Finset G) (R : G → G → Prop) [DecidableRel R]
    (γ : ℝ) (U : Finset G) :=
  ∑ x ∈ U, ((badPartners H R γ U x).card:ℝ)

private theorem bad_average (hs : ∀ x y, R x y → R y x) (hγ : 0 ≤ γ) :
    ∑ u ∈ H, badCount H R γ (nbr H R u) ≤ γ * H.card^3 := by
  let B (x y : G) := ((common H R x y).card:ℝ) < γ * H.card
  have he (u : G) : badCount H R γ (nbr H R u) =
      ∑ x ∈ H, ∑ y ∈ H, if B x y then (if R x u ∧ R y u then (1:ℝ) else 0) else 0 := by
    simp only [badCount,badPartners,nbr,filter_filter,indicator_sum,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : R u x ↔ R x u := ⟨hs u x,hs x u⟩
    by_cases h : R x u
    · simp only [h₁,h,if_true,true_and]
      refine sum_congr rfl fun y _ => ?_
      have h₂ : R u y ↔ R y u := ⟨hs u y,hs y u⟩
      unfold B
      split_ifs <;> tauto
    · simp [h₁,h]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ H, ∑ _y ∈ H, γ * H.card := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      by_cases h : B x y
      · simp only [if_pos h, sum_boole]
        exact le_of_lt h
      · simp only [if_neg h,sum_const_zero]
        positivity
    _ = _ := by simp; ring

private theorem select_neighbourhood (hH : H.Nonempty)
    (hs : ∀ x y, R x y → R y x) (hβ : 0 < β)
    (he : β * H.card^2 ≤ ∑ u ∈ H, ((nbr H R u).card:ℝ)) :
    ∃ u ∈ H, β/3 * H.card ≤ (nbr H R u).card / (2:ℝ) ∧
      8 * badCount H R (β^2/128) (nbr H R u) ≤ ((nbr H R u).card:ℝ)^2 := by
  have hh := size_pos hH
  let γ := β^2/128
  have ha := bad_average (H := H) hs (show 0 ≤ γ by unfold γ; positivity)
  have hc := (pow_le_pow_left₀ (by positivity) he 2).trans
    (finite_cs H fun u => (nbr H R u).card)
  have hcs : β^2 * H.card^3 ≤ ∑ u ∈ H, ((nbr H R u).card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [hc]
  obtain ⟨u,hu,h⟩ : ∃ u ∈ H, 15/16 * β^2 * H.card^2 ≤
      ((nbr H R u).card:ℝ)^2 - 8 * badCount H R γ (nbr H R u) := by
    apply exists_le_of_sum_le hH
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib, ← mul_sum]
    unfold γ at *
    linarith only [hcs,ha]
  have hb : 0 ≤ badCount H R γ (nbr H R u) := sum_nonneg fun _ _ => by positivity
  refine ⟨u,hu,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2:ℕ) ≠ 0 by decide)).mp
    linarith only [h,hb,show 0 ≤ β^2 * (H.card:ℝ)^2 by positivity]
  · change 8 * badCount H R γ _ ≤ _
    linarith only [h,show 0 ≤ β^2 * (H.card:ℝ)^2 by positivity]

variable [AddCommGroup G] [DecidableEq G] {W : Finset G}

private def pairs (W : Finset G) (d : G) :=
  (W ×ˢ W).filter fun z => z.1 + z.2 = d

private def walks (W : Finset G) (d : G) :=
  ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter fun z =>
    z.1.1 + z.1.2 + (z.2.1 + z.2.2) = d

private theorem two_step (hs : ∀ x y, R x y → R y x)
    (hw : ∀ x ∈ H, ∀ y ∈ H, R x y → x-y ∈ W) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    (common H R x y).card ≤ (pairs W (x-y)).card := by
  apply card_le_card_of_injOn (fun a => (x-a,a-y))
  · intro a ha
    obtain ⟨ha,hx',hy'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hw _ hx _ ha hx',hw _ ha _ hy (hs _ _ hy')⟩,
      by dsimp; abel⟩
  · intro a _ b _ he
    exact sub_right_inj.mp (congrArg Prod.fst he)

private theorem four_step (hs : ∀ x y, R x y → R y x)
    (hw : ∀ x ∈ H, ∀ y ∈ H, R x y → x-y ∈ W)
    (hγ : 0 ≤ γ) {U : Finset G} (hu : U ⊆ H)
    {x y : G} (hx : x ∈ U) (hy : y ∈ U)
    (hx' : ((badPartners H R γ U x).card:ℝ) ≤ U.card / 4)
    (hy' : ((badPartners H R γ U y).card:ℝ) ≤ U.card / 4) :
    (U.card:ℝ)/2 * (γ * H.card)^2 ≤ (walks W (x-y)).card := by
  let B := badPartners H R γ U x ∪ badPartners H R γ U y
  let Z := U \ B
  have hc : (U.card:ℝ)/2 ≤ Z.card := by
    have hh : (Z.card:ℝ) + B.card = U.card := by
      exact_mod_cast card_sdiff_add_card_eq_card
        (show B ⊆ U from union_subset (filter_subset _ _) (filter_subset _ _))
    have hb : (B.card:ℝ) ≤ (badPartners H R γ U x).card + (badPartners H R γ U y).card :=
      by exact_mod_cast card_union_le _ _
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  apply fiber_bound _ Z (fun p => x-(p.1.1+p.1.2))
  intro z hz
  obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
  have hh (a : G) (ha : z ∉ badPartners H R γ U a) : γ * H.card ≤ (common H R a z).card :=
    le_of_not_gt fun h => ha (mem_filter.mpr ⟨hz,h⟩)
  have hz₀ := hh x (fun h => hb (mem_union.mpr (.inl h)))
  have hz₁ := hh y (fun h => hb (mem_union.mpr (.inr h)))
  rw [show common H R y z = common H R z y by
    ext w; simp only [common,mem_filter]; tauto] at hz₁
  rw [sq]
  apply le_trans (mul_le_mul (hz₀.trans (Nat.cast_le.mpr (two_step hs hw (hu hx) (hu hz))))
    (hz₁.trans (Nat.cast_le.mpr (two_step hs hw (hu hz) (hu hy)))) (by positivity) (by positivity))
  rw [← Nat.cast_mul,← card_product,Nat.cast_le]
  apply card_le_card
  intro p hp
  obtain ⟨hp,hq⟩ := mem_product.mp hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hq,hf⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,
    by rw [he,hf]; abel⟩,by rw [he]; abel⟩

/-- Lemma 5.4, including the neighbourhood restriction on the selected set. -/
theorem neighborhood (hH : H.Nonempty)
    (hs : ∀ x y, R x y → R y x) (hβ : 0 < β)
    (he : β * H.card^2 ≤ ∑ u ∈ H, ((nbr H R u).card:ℝ))
    (hw : ∀ x ∈ H, ∀ y ∈ H, R x y → x-y ∈ W)
    {M : ℝ} (hm : (W.card:ℝ) ≤ M * H.card) :
    ∃ u ∈ H, ∃ V ⊆ nbr H R u, β/3 * H.card ≤ (V.card:ℝ) ∧
      ((V-V).card:ℝ) ≤ 147456 * M^4 * β⁻¹^6 * V.card := by
  obtain ⟨u,hu,hl,hb⟩ := select_neighbourhood hH hs hβ he
  let U := nbr H R u
  let γ := β^2/128
  let f := fun x => ((badPartners H R γ U x).card:ℝ)
  let V := U.filter fun x => f x ≤ (U.card:ℝ)/4
  have hγ : 0 < γ := by unfold γ; positivity
  have hv : β/3 * H.card ≤ (V.card:ℝ) := hl.trans (retain_half f (fun _ => by
    unfold f; positivity) hb)
  refine ⟨u,hu,V, filter_subset _ _,hv,?_⟩
  have hh := size_pos hH
  have hwalk : ((V-V).card:ℝ) * (β/3 * H.card * (γ * H.card)^2) ≤ (W.card:ℝ)^4 := by
    let T := (W ×ˢ W) ×ˢ (W ×ˢ W)
    have hT : (T.card:ℝ) = (W.card:ℝ)^4 := by simp [T]; ring
    rw [← hT]
    apply fiber_bound T _ (fun z => z.1.1 + z.1.2 + (z.2.1 + z.2.2))
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hd
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
      (four_step hs hw hγ.le (filter_subset _ _) hx hy hx' hy')
  have hw' := hwalk.trans (pow_le_pow_left₀ (by positivity) hm 4)
  have hb' : (0:ℝ) < β/3 * H.card * (γ * H.card)^2 := by positivity
  apply le_of_mul_le_mul_right _ hb'
  refine hw'.trans ?_
  calc
    _ = 147456 * M^4 * β⁻¹^6 * (β/3 * H.card) * (β/3 * H.card * (γ * H.card)^2) := by
      unfold γ
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity)) hb'.le

end EvenPowerDigits.Dim
