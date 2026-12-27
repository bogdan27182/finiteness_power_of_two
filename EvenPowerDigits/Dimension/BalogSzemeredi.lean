module

public import EvenPowerDigits.Dimension.Neighborhood
public import EvenPowerDigits.Dimension.Energy

@[expose] public section


/-! The two-set Balog–Szemerédi–Gowers argument. First stop at a level at
which the popular differences have controlled growth. The graph lemma at
that level gives translates with both good overlap and small doubling. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B H : Finset G}
    {β α M T : ℝ} {r : ℕ}

noncomputable def popularDiff (A H : Finset G) (β : ℝ) :=
  (H-H).filter fun w => β * A.card ≤ overlap A w

private theorem popular_edges (hA : A.Nonempty)
    (he : 2 * β * A.card * H.card^2 ≤ energy A H) :
    β * H.card^2 ≤ ∑ u ∈ H,
      ((nbr H (fun x y => β * A.card ≤ overlap A (x-y)) u).card:ℝ) := by
  let f := fun z : G × G => overlap A (z.1-z.2)
  have hh : 2 * β * A.card * (H ×ˢ H).card ≤ ∑ z ∈ H ×ˢ H, f z := by
    rw [card_product,Nat.cast_mul,sum_product,← sq]
    exact he
  have hp := popular f (size_pos hA) (fun _ _ => overlap_le _ _) hh
  rw [card_product,Nat.cast_mul,← sq,indicator_sum,sum_product] at hp
  simp only [nbr,indicator_sum]
  exact hp

private theorem selected_shifts (hA : A.Nonempty) (hH : H.Nonempty) (hβ : 0 < β)
    (he : 2 * β * A.card * H.card^2 ≤ energy A H)
    (hm : ((popularDiff A H β).card:ℝ) ≤ M * H.card) :
    ∃ U : Finset G, β/3 * H.card ≤ (U.card:ℝ) ∧
      (∀ u ∈ U, β * A.card ≤ overlap A u) ∧
      ((U-U).card:ℝ) ≤ 147456 * M^4 * β⁻¹^6 * U.card := by
  obtain ⟨u,_,V,hv,hv',hd⟩ := neighborhood hH
    (fun x y h => by rw [overlap_symm A y x]; exact h)
    hβ (popular_edges hA he)
    (fun x hx y hy h => mem_filter.mpr ⟨mem_sub.mpr ⟨x,hx,y,hy,rfl⟩,h⟩) hm
  let U := V.image fun v => v-u
  have hc : U.card = V.card := card_image_of_injective _ fun _ _ h => sub_left_inj.mp h
  refine ⟨U,by rwa [hc],?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [overlap_symm]
    exact (mem_filter.mp (hv hx)).2
  · rw [hc]
    apply le_trans _ hd
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_sub.mpr ⟨a,ha,b,hb,by abel⟩

private theorem extract_left (hU : H.Nonempty) (hβ : 0 < β)
    (he : ∀ u ∈ H, β * A.card ≤ overlap A u)
    (hd : ((H-H).card:ℝ) ≤ 147456 * M^4 * β⁻¹^6 * H.card) :
    ∃ X ⊆ A, β/2 * A.card ≤ (X.card:ℝ) ∧
      ((X+H).card:ℝ) ≤ 589824 * M^4 * β⁻¹^8 * X.card := by
  let f := fun x => ((H.filter fun u => x+u ∈ A).card:ℝ)
  let X := A.filter fun x => β/2 * H.card ≤ f x
  have hu := size_pos hU
  have hf : 2 * (β/2) * H.card * A.card ≤ ∑ x ∈ A, f x := by
    unfold f
    rw [swap_counts,show 2 * (β/2) * H.card * A.card =
      (H.card:ℝ) * (β * A.card) by ring, ← nsmul_eq_mul,← sum_const]
    exact sum_le_sum he
  have hx : β/2 * A.card ≤ (X.card:ℝ) := popular f hu
    (fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)) hf
  refine ⟨X,filter_subset _ _,hx,?_⟩
  have hh : ((X+H).card:ℝ) * (β/2 * H.card) ≤ (A.card:ℝ) * (H-H).card := by
    rw [← Nat.cast_mul,← card_product]
    apply fiber_bound _ _ (fun z => z.1 + z.2)
    intro z hz
    obtain ⟨a,ha,w,hw,rfl⟩ := mem_add.mp hz
    apply le_trans (mem_filter.mp ha).2
    unfold f
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun u => (a+u,w-u))
    · intro u hu
      obtain ⟨hu,ha⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_sub.mpr ⟨w,hw,u,hu,rfl⟩⟩,by dsimp; abel⟩
    · intro x _ y _ hxy
      exact add_left_cancel (congrArg Prod.fst hxy)
  apply le_of_mul_le_mul_right _ (show 0 < β/2 * H.card by positivity)
  refine (hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
  calc
    _ = 589824 * M^4 * β⁻¹^8 * (β/2*A.card) * (β/2 * H.card) := by field_simp; ring
    _ ≤ _ := by gcongr

private theorem stop_at_small_growth (hA : A.Nonempty) (hB : B.Nonempty)
    {x : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (hr : (A.card:ℝ) ≤ T^r * B.card)
    (he : 4/x * A.card * B.card^2 ≤ energy A B) :
    ∃ (H : Finset G) (β : ℝ), (B.card:ℝ) ≤ H.card ∧
      (x^(2^r))⁻¹ ≤ β ∧ 2 * β * A.card * H.card^2 ≤ energy A H ∧
      ((popularDiff A H β).card:ℝ) ≤ (T * x^(2^r)) * H.card := by
  induction r generalizing B x with
  | zero =>
    simp only [pow_zero,pow_one,one_mul] at hr ⊢
    let W := popularDiff A B (2/x)
    have hw := differences_card A W (c := 2/x * A.card) fun _ h => (mem_filter.mp h).2
    have ha := size_pos hA
    have hp : 0 < x := by linarith
    refine ⟨B,2/x,le_rfl,by rw [← one_div]; gcongr; norm_num,by rwa [show 2*(2/x)=4/x by ring],?_⟩
    change (W.card:ℝ) ≤ _
    calc
      _ ≤ x * A.card := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2/x * A.card by positivity)
        refine hw.trans ?_
        field_simp
        linarith
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left hp.le hT
  | succ r ih =>
    have hp : 0 < x := by linarith
    let W := popularDiff A B (2/x)
    by_cases hw : (W.card:ℝ) ≤ (T * x^(2^(r+1))) * B.card
    · have hpow : x ≤ x^(2^(r+1)) := le_self_pow₀ hx (by positivity)
      refine ⟨B,2/x,le_rfl,?_,by rwa [show 2*(2/x)=4/x by ring],hw⟩
      rw [← one_div]
      gcongr
      norm_num
    have hb : T * B.card ≤ (W.card:ℝ) := le_trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ hx)) (by positivity)) (le_of_not_ge hw)
    have hb' : (B.card:ℝ) ≤ W.card :=
      (le_mul_of_one_le_left (by positivity) hT).trans hb
    have hw' : W.Nonempty := card_pos.mp (by exact_mod_cast (size_pos hB).trans_le hb')
    have hr' : (A.card:ℝ) ≤ T^r * W.card := by
      rw [pow_succ, mul_assoc] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _))
    have he' : 4/x^2 * A.card * W.card^2 ≤ energy A W := by
      rw [show (4:ℝ)/x^2 = (2/x)^2 by ring]
      exact energy_lower hA (by positivity) fun _ h => (mem_filter.mp h).2
    obtain ⟨H,β,hb'',hβ,he'',hs⟩ := ih hw' (one_le_pow₀ hx) hr' he'
    rw [pow_succ' (2:ℕ) r, pow_mul]
    exact ⟨H,β,hb'.trans hb'',hβ,he'',hs⟩

noncomputable def cost (α : ℝ) (r : ℕ) := 589824 * ((4/α)^(2^r))^12

theorem cost_ge (hα : 0 < α) (ha : α ≤ 1) (r : ℕ) : 1 ≤ cost α r := by
  have hx : 1 ≤ 4/α := (one_le_div hα).mpr (by linarith)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ hx))

/-- Lemma 5.5. We take T at least one with T^r ≥ |A|/|B|, so T = L^(1/r)
is allowed. The explicit cost is the same for the size and growth tests. -/
theorem small_sumsets (hA : A.Nonempty) (hB : B.Nonempty)
    (hα : 0 < α) (ha : α ≤ 1)
    (he : α * A.card * B.card^2 ≤ energy A B)
    (hT : 1 ≤ T) (hr : (A.card:ℝ) ≤ T^r * B.card) :
    ∃ X ⊆ A, ∃ U : Finset G,
      A.card / cost α r ≤ (X.card:ℝ) ∧ B.card / cost α r ≤ (U.card:ℝ) ∧
      ((X+U).card:ℝ) ≤ cost α r * T^4 * X.card := by
  let D := (4/α)^(2^r)
  have hx : 1 ≤ 4/α := (one_le_div hα).mpr (by linarith)
  have hd : 1 ≤ D := one_le_pow₀ hx
  have hd' : 0 < D := by linarith
  obtain ⟨H,β,hb,hβ,he',hh⟩ := stop_at_small_growth hA hB hx hT hr
    (by rwa [show 4/(4/α) = α by field_simp])
  change D⁻¹ ≤ β at hβ
  have hp := lt_of_lt_of_le (inv_pos.mpr hd') hβ
  have hH : H.Nonempty := card_pos.mp (by exact_mod_cast (size_pos hB).trans_le hb)
  obtain ⟨U,hu,hU,hU'⟩ := selected_shifts hA hH hp he' hh
  have hU₀ : U.Nonempty := card_pos.mp (by
    have := size_pos hH
    exact_mod_cast lt_of_lt_of_le (show 0 < β/3 * H.card by positivity) hu)
  obtain ⟨X,hx',hl,hh'⟩ := extract_left hU₀ hp hU hU'
  have hc : 3 * D ≤ cost α r := by
    have h := le_self_pow₀ hd (show (12:ℕ) ≠ 0 by decide)
    change 3*D ≤ 589824 * D^12
    linarith
  have hl' : 1 / cost α r ≤ β / 3 := by
    calc
      _ ≤ 1 / (3*D) := by gcongr
      _ = D⁻¹ / 3 := by ring
      _ ≤ _ := by gcongr
  refine ⟨X,hx',U,?_,?_,hh'.trans ?_⟩
  · rw [show A.card / cost α r = 1 / cost α r * A.card by ring]
    exact (mul_le_mul_of_nonneg_right (hl'.trans (by linarith : β/3 ≤ β/2))
      (by positivity)).trans hl
  · rw [show B.card / cost α r = 1 / cost α r * B.card by ring]
    exact (mul_le_mul hl' hb (by positivity) (by positivity)).trans hu
  · have hi : β⁻¹ ≤ D := (inv_le_comm₀ hp hd').mpr hβ
    change 589824 * (T * D)^4 * β⁻¹^8 * X.card ≤ _
    calc
      _ ≤ 589824 * (T * D)^4 * D^8 * X.card := by gcongr
      _ = _ := by unfold cost D; ring

theorem cost_upper (hα : 0 < α) (ha : α ≤ 1) (hr : 1 ≤ r) :
    cost α r ≤ (32/α)^(32^r) := by
  have ht : 1 ≤ 32/α := (one_le_div hα).mpr (by linarith)
  have he : 4 + 2^r * 12 ≤ (32:ℕ)^r := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 16) hr
    rw [pow_one] at hh
    rw [show (32:ℕ) = 2*16 by decide,mul_pow]
    have hl := Nat.mul_le_mul_left (2^r) hh
    have : 0 < (2:ℕ)^r := by positivity
    omega
  calc
    _ ≤ (32/α)^4 * ((32/α)^(2^r))^12 := by
      unfold cost
      have hh : (32:ℝ) ≤ 32/α := (le_div_iff₀ hα).mpr (by linarith)
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh _)
      · gcongr; norm_num
    _ = (32/α)^(4+2^r*12) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ ht he

end EvenPowerDigits.Dim
