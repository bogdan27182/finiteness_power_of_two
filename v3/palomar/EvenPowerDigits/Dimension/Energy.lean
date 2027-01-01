module

public import EvenPowerDigits.Dimension.Counting

@[expose] public section


/-! Additive energy, popular differences and the iteration step of Lemma 5.5.
The lemmas allow an arbitrary abelian group. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def overlap (A : Finset G) (d : G) : ℝ :=
  (A.filter fun a => a+d ∈ A).card

noncomputable def reprs (A B : Finset G) (z : G) : ℝ :=
  (B.filter fun b => z-b ∈ A).card

noncomputable def energy (A B : Finset G) : ℝ :=
  ∑ b ∈ B, ∑ c ∈ B, overlap A (b-c)

theorem overlap_symm (A : Finset G) (x y : G) : overlap A (x-y) = overlap A (y-x) := by
  unfold overlap
  congr 1
  apply card_bij' (fun a _ => a+(x-y)) (fun a _ => a+(y-x))
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,by rw [show a+(x-y)+(y-x) = a by abel]; exact ha⟩
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,by rw [show a+(y-x)+(x-y) = a by abel]; exact ha⟩
  · intros; abel
  · intros; abel

theorem overlap_le (A : Finset G) (d : G) : overlap A d ≤ A.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

theorem reprs_le (A B : Finset G) (z : G) : reprs A B z ≤ B.card :=
  Nat.cast_le.mpr (card_filter_le _ _)

theorem reprs_as_pairs (A B : Finset G) (z : G) :
    reprs A B z = (((A ×ˢ B).filter fun a => a.1 + a.2 = z).card:ℝ) := by
  unfold reprs
  congr 1
  apply card_bij' (fun b _ => (z-b,b)) (fun a _ => a.2)
  · intro b hb
    obtain ⟨hb,h⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h,hb⟩,sub_add_cancel _ _⟩
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨h,h'⟩ := mem_product.mp ha
    exact mem_filter.mpr ⟨h',by rw [← he,add_sub_cancel_right]; exact h⟩
  · intros; rfl
  · intro a ha
    rw [← (mem_filter.mp ha).2,add_sub_cancel_right]

private theorem energy_aux (A B S : Finset G) :
    ∑ z ∈ S, reprs A B z ^ 2 =
      ∑ b ∈ B, ∑ c ∈ B, (((S.filter fun z => z-b ∈ A ∧ z-c ∈ A).card):ℝ) := by
  simp only [reprs,indicator_sum,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun z _ => by
    by_cases h : z-b ∈ A <;> simp [h]

theorem energy_le (A B S : Finset G) : ∑ z ∈ S, reprs A B z ^ 2 ≤ energy A B := by
  rw [energy_aux]
  refine sum_le_sum fun b _ => sum_le_sum fun c _ => Nat.cast_le.mpr ?_
  apply card_le_card_of_injOn (fun z => z-b)
  · intro z hz
    obtain ⟨_,hb,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hb,by rw [show z-b+(b-c)=z-c by abel]; exact hc⟩
  · intro x _ y _ h
    exact sub_left_inj.mp h

theorem energy_eq (A B S : Finset G) (h : A+B ⊆ S) :
    ∑ z ∈ S, reprs A B z ^ 2 = energy A B := by
  apply le_antisymm (energy_le A B S)
  rw [energy_aux]
  refine sum_le_sum fun b hb => sum_le_sum fun c _ => Nat.cast_le.mpr ?_
  apply card_le_card_of_injOn (fun a => a+b)
  · intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h (add_mem_add ha hb),by simpa,
      by rw [add_sub_assoc]; exact hc⟩
  · intro x _ y _ he
    exact add_right_cancel he

theorem sum_overlap (A B : Finset G) :
    ∑ b ∈ B, overlap A b = ∑ z ∈ A, reprs A B z := by
  unfold reprs overlap
  symm
  rw [swap_counts]
  apply sum_congr rfl
  intro b _
  congr 1
  apply card_bij' (fun z _ => z-b) (fun a _ => a+b)
  · intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h,by simpa using hz⟩
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h,by simpa using ha⟩
  · simp
  · simp

theorem differences_card (A W : Finset G) {c : ℝ} (h : ∀ w ∈ W, c ≤ overlap A w) :
    W.card * c ≤ (A.card:ℝ)^2 := by
  rw [sq,← Nat.cast_mul,← card_product]
  apply fiber_bound _ W (fun z => z.2 - z.1)
  intro w hw
  refine (h w hw).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun a => (a,a+w))
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,h⟩,by dsimp; abel⟩
  · intro a _ b _ he
    exact congrArg Prod.fst he

theorem energy_lower {A W : Finset G} (hA : A.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w ∈ W, c * A.card ≤ overlap A w) :
    c^2 * A.card * W.card^2 ≤ energy A W := by
  have he : c * A.card * W.card ≤ ∑ z ∈ A, reprs A W z := by
    rw [← sum_overlap,mul_comm _ (W.card:ℝ), ← nsmul_eq_mul,← sum_const]
    exact sum_le_sum h
  have hh := (pow_le_pow_left₀ (by positivity) he 2).trans
    ((finite_cs A _).trans (mul_le_mul_of_nonneg_left (energy_le A W A) (by positivity)))
  apply le_of_mul_le_mul_left _ (size_pos hA)
  linarith only [hh]

end EvenPowerDigits.Dim
