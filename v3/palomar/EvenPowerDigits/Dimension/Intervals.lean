module

public import EvenPowerDigits.Dimension.Pruning

@[expose] public section


/-! Disjoint intervals of splitting in the tree. -/

namespace EvenPowerDigits.Dim

open Finset Real
open scoped Pointwise

/-- All selected intervals [i,i+s) lie in [t,m) and are disjoint. -/
structure Intervals (m t s : ℕ) (J : Finset ℕ) : Prop where
  lower : ∀ i ∈ J, t ≤ i
  upper : ∀ i ∈ J, i+s ≤ m
  apart : ∀ i ∈ J, ∀ j ∈ J, i < j → i+s ≤ j

variable {m t s : ℕ} {J : Finset ℕ}

theorem Intervals.rest (h : Intervals m t s J) (hn : J.Nonempty) :
    Intervals m (J.min' hn+s) s (J.erase (J.min' hn)) := by
  refine ⟨?_,fun i hi => h.upper i (mem_of_mem_erase hi),fun i hi j hj =>
    h.apart i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
  intro i hi
  obtain ⟨hne,hi'⟩ := mem_erase.mp hi
  exact h.apart _ (min'_mem _ _) _ hi' ((min'_le _ _ hi').lt_of_ne hne.symm)

theorem Intervals.length (h : Intervals m t s J) (ht : t ≤ m) : t + s*J.card ≤ m := by
  induction J using Finset.strongInductionOn generalizing t with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|hn
    · simpa
    have hh := ih _ (erase_ssubset (min'_mem J hn)) (h.rest hn) (h.upper _ (min'_mem J hn))
    have hc := card_erase_add_one (min'_mem J hn)
    have hl := h.lower _ (min'_mem J hn)
    rw [← hc,mul_add,mul_one]
    omega

theorem spaced (hs : 1 ≤ s) (T : Finset ℕ) (ht : T ⊆ range m) :
    ∃ J ⊆ T, Intervals m 0 s J ∧ T.card ≤ s*(J.card+1) := by
  let C := fun r => T.filter fun x => x%s = r
  have hh (i : ℕ) (_ : i ∈ T) : i%s ∈ range s := mem_range.mpr (Nat.mod_lt i hs)
  have he := sum_fiberwise_of_maps_to hh (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  obtain ⟨r,_,hr⟩ := (range s).exists_max_image (fun r => (C r).card) (nonempty_range_iff.mpr
    (by omega))
  have hg : T.card ≤ s * (C r).card := by
    rw [← he]
    exact (sum_le_sum hr).trans_eq (by simp)
  have hn (i j) (hi : i ∈ C r) (hj : j ∈ C r) (hij : i < j) : i+s ≤ j := by
    have h : j ≡ i [MOD s] := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    exact le_of_not_gt fun h' => hij.not_ge (h.le_of_lt_add h')
  let J := (C r).filter fun x => x+s ≤ m
  refine ⟨J,(filter_subset _ _).trans (filter_subset _ _),⟨fun _ _ => Nat.zero_le _,
    fun _ hi => (mem_filter.mp hi).2,fun i hi j hj => hn i j (mem_filter.mp hi).1
      (mem_filter.mp hj).1⟩,hg.trans (Nat.mul_le_mul_left s ?_)⟩
  have hb : ((C r).filter fun x => ¬x+s ≤ m).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    have hi' := mem_range.mp (ht (mem_filter.mp hi).1)
    have hj' := mem_range.mp (ht (mem_filter.mp hj).1)
    rcases lt_trichotomy i j with h|h|h
    · have := hn _ _ hi hj h
      omega
    · exact h
    · have := hn _ _ hj hi h
      omega
  have hh : J.card + ((C r).filter fun x => ¬x+s ≤ m).card = (C r).card :=
    card_filter_add_card_filter_not _
  omega

variable {P : ℕ} [NeZero P]

theorem many_splits {X : Finset (Level P m)} (hX : X.Nonempty) (hs : 1 ≤ s)
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hp : (P:ℝ) ≤ (a-1)*b) :
    ∃ Y ⊆ X, Y.Nonempty ∧ ∃ J : Finset ℕ,
      Intervals m 0 s J ∧ (∀ i ∈ J, Splits Y i) ∧
      log X.card ≤ m * log a + s * (J.card+1:ℝ) * log b := by
  obtain ⟨Y,hY,hw,T,ht,hb',hc⟩ := prune hX m ha hb hp
  obtain ⟨J,hj,hi,hl⟩ := spaced hs T ht
  refine ⟨Y,hw.1,hY,J,hi,fun i hh => hb' i (hj hh),?_⟩
  have he : X.image (proj m) = X := by
    ext x
    simp
  rw [he] at hc
  have h := Real.log_le_log (size_pos hX) hc
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.log_pos hb).le) _)

end EvenPowerDigits.Dim
