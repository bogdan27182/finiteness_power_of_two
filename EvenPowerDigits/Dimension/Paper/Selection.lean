module

public import EvenPowerDigits.Dimension.Paper.Children

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable {p M m s t u : ℕ} [NeZero p] {X : Finset (Level p M)}

omit [NeZero p] in
theorem fork {r : ℕ}
    (h : ∀ x ∈ X, (lifts X t (t+r) x).card = 1 ∧ 2 ≤ (lifts X t (t+r+1) x).card) :
    Splits X (t+r) := by
  intro x hx
  obtain ⟨hl,hu⟩ := h x hx
  have hn : ∃ y ∈ X, proj t y = proj t x ∧ proj (t+r+1) y ≠ proj (t+r+1) x := by
    by_contra! hh
    have hc : (lifts X t (t+r+1) x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨a',ha',he,rfl⟩ := mem_lifts.mp ha
      obtain ⟨b',hb',hf,rfl⟩ := mem_lifts.mp hb
      exact (hh a' ha' he).trans (hh b' hb' hf).symm
    omega
  obtain ⟨y,hy,he,hn⟩ := hn
  exact ⟨y,hy,card_le_one.mp hl.le _ (mem_lifts.mpr ⟨y,hy,he,rfl⟩) _
    (mem_lifts.mpr ⟨x,hx,rfl,rfl⟩),hn⟩

theorem many (hX : X.Nonempty) (hs : 1 ≤ s) (hM : m*s = M)
    (hr : ∀ j < m, Regular X (j*s) ((j+1)*s) true) :
    ∃ (T : Finset ℕ) (r : ℕ → ℕ), T ⊆ range m ∧
      (∀ j ∈ T, r j < s ∧ Splits X (j*s+r j)) ∧
      (X.card:ℝ) ≤ (p:ℝ)^(s*T.card) := by
  choose! a r h using hr
  let T := (range m).filter fun j => 2 ≤ 2^a j
  refine ⟨T,r,filter_subset _ _,?_,?_⟩
  · intro j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    obtain ⟨ht,hg⟩ := h j (mem_range.mp hj)
    rw [add_mul,one_mul,Nat.add_sub_cancel_left] at ht
    exact ⟨ht,fork
      (fun x hx => (hg x hx).2 rfl ha)⟩
  let D := fun j => if 2 ≤ 2^a j then (p:ℝ)^s else 1
  have he : (X.card:ℝ) ≤ ∏ j ∈ range m, D j := by
    refine count_upper (l := fun j => j*s) hX (by simp) hM
      (fun j _ => Nat.mul_le_mul_right _ (Nat.le_succ j))
      (fun j _ => by unfold D; split <;> positivity) ?_
    intro j hj x hx
    by_cases ha : 2 ≤ 2^a j
    · have hh := lifts_card (show j*s ≤ (j+1)*s by gcongr;omega) X x
      rw [show (j+1)*s - j*s = s by rw [add_mul,one_mul]; omega] at hh
      rw [show D j = (p:ℝ)^s by simp [D,ha]]
      exact_mod_cast hh
    have hh := ((h j hj).2 x hx).1.2
    rw [show D j = 1 by simp [D,ha]]
    exact_mod_cast (show (lifts X (j*s) ((j+1)*s) x).card ≤ 1 by omega)
  refine he.trans_eq ?_
  rw [pow_mul]
  simp only [D,← prod_filter,prod_const,T]

theorem parity {T : Finset ℕ} (ht : T ⊆ range m) :
    ∃ U ⊆ T, Intervals m 0 2 U ∧ T.card ≤ 2*U.card+1 := by
  let V := T.filter (fun j => j+2 ≤ m)
  let A := V.filter (fun j => j%2 = 0)
  let B := V.filter (fun j => ¬ j%2 = 0)
  have he : T.card ≤ A.card + B.card + 1 := by
    have hh : (T.filter fun j => ¬j+2 ≤ m).card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      have := mem_range.mp (ht hj)
      have := mem_range.mp (ht hk)
      omega
    have h₁ : A.card+B.card = V.card := card_filter_add_card_filter_not _
    have h₂ : V.card + (T.filter fun j => ¬ j+2 ≤ m).card = T.card :=
      card_filter_add_card_filter_not _
    omega
  have pair (U : Finset ℕ) (hu : U ⊆ V) (hp : ∀ i ∈ U, ∀ j ∈ U, i%2 = j%2) :
      U ⊆ T ∧ Intervals m 0 2 U := by
    refine ⟨hu.trans (filter_subset _ _),⟨fun _ _ => Nat.zero_le _,
      fun i hi => (mem_filter.mp (hu hi)).2,?_⟩⟩
    intro i hi j hj hij
    have := hp i hi j hj
    omega
  rcases le_total A.card B.card with h|h
  · have hb := pair B (filter_subset _ _) (fun i hi j hj => by
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega)
    exact ⟨B,hb.1,hb.2,by omega⟩
  have ha := pair A (filter_subset _ _)
    (fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact ⟨A,ha.1,ha.2,by omega⟩

theorem choose_starts (hX : X.Nonempty) (hs : 1 ≤ s) (hM : m*s = M)
    (hr : ∀ j < m, Regular X (j*s) ((j+1)*s) true) :
    ∃ J : Finset ℕ, Intervals M 0 s J ∧ 2*J.card ≤ m ∧
      (∀ j ∈ J, Splits X j) ∧ (X.card:ℝ) ≤ (p:ℝ)^(s*(2*J.card+1)) := by
  obtain ⟨T,r,ht,hr',he⟩ := many hX hs hM hr
  obtain ⟨U,hu,hj,hc⟩ := parity ht
  let f := fun j => j*s+r j
  have sep (i) (hi : i ∈ U) (j) (hj' : j ∈ U) (hij : i < j) : f i+s ≤ f j := by
    have h := Nat.mul_le_mul_right s (hj.apart i hi j hj' hij)
    rw [add_mul] at h
    have hw := (hr' i (hu hi)).1
    unfold f
    omega
  have inj : Set.InjOn f ↑U := by
    intro i hi j hj' hf
    rcases lt_trichotomy i j with h|h|h
    · have := sep i hi j hj' h; omega
    · exact h
    have := sep j hj' i hi h; omega
  refine ⟨U.image f,⟨fun _ _ => Nat.zero_le _,?_,?_⟩,?_,?_,?_⟩
  · intro j h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hb := (Nat.mul_le_mul_right s (hj.upper i hi)).trans hM.le
    have hw := (hr' i (hu hi)).1
    rw [add_mul] at hb
    unfold f
    omega
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
    rcases lt_trichotomy i j with h|h|h
    · exact sep i hi j hj' h
    · subst j; omega
    have := sep j hj' i hi h; omega
  · rw [card_image_of_injOn inj]
    simpa using hj.length (Nat.zero_le _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hr' i (hu hi)).2
  rw [card_image_of_injOn inj]
  refine he.trans (pow_le_pow_right₀ ?_ (Nat.mul_le_mul_left s hc))
  exact_mod_cast (show 1 ≤ p from Nat.pos_of_ne_zero (NeZero.ne _))

end
end EvenPowerDigits.Dim.Paper
