import EvenPowerDigits.Higher.Class

/-! Any interval containing at least one, and at most seven, full periods.
All constants are independent of the shift, class and starting exponent. -/

namespace EvenPowerDigits.Higher

open Finset Lift

variable {s w m T T' : ℕ} {τ : ℤ}

theorem segment_mono (h : T ≤ T') : segment s w m T τ ⊆ segment s w m T' τ := by
  intro n hn
  obtain ⟨⟨t,ht,he⟩,hp⟩ := mem_segment.mp hn
  exact mem_segment.mpr ⟨⟨t,ht.trans_le h,he⟩,hp⟩

theorem segment_split (s w m T T' : ℕ) (τ : ℤ) :
    segment s w m (T+T') τ =
      segment s w m T τ ∪ segment s w (m+period s*T) T' τ ∧
    Disjoint (segment s w m T τ) (segment s w (m+period s*T) T' τ) := by
  constructor
  · ext n
    simp only [mem_union,mem_segment]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp⟩
      rcases lt_or_ge t T with h|h
      · exact .inl ⟨⟨t,h,rfl⟩,hp⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      exact .inr ⟨⟨k,by omega,by ring⟩,hp⟩
    rintro (⟨⟨t,ht,rfl⟩,hp⟩|⟨⟨t,ht,rfl⟩,hp⟩)
    · exact ⟨⟨t,by omega,rfl⟩,hp⟩
    exact ⟨⟨T+t,by omega,by ring⟩,hp⟩
  apply disjoint_left.mpr
  intro n hn hn'
  obtain ⟨⟨t,ht,rfl⟩,_⟩ := mem_segment.mp hn
  obtain ⟨⟨k,_,he⟩,_⟩ := mem_segment.mp hn'
  have := Nat.mul_lt_mul_of_pos_left ht (period_pos s)
  omega

theorem affine_period (w : ℕ) (c d : ℤ) (t : ℕ) :
    affine w c d (5^w+t) = affine w c d t := by
  unfold affine
  push_cast
  rw [mul_add,mul_comm c (5^w),add_assoc,add_comm ((5:ℤ)^w*c),Int.add_mul_emod_self_left]

theorem Affine.next_card (A : Affine s w m τ) :
    (segment s w (m+period s*5^w) (5^w) τ).card = (segment s w m (5^w) τ).card := by
  symm
  have he (t : ℕ) : Low (s+w) (m + period s * 5^w + period s*t) τ ↔
      Low (s+w) (m + period s*t) τ := by
    rw [add_assoc,← Nat.mul_add,A.pass,A.pass,affine_period]
  refine card_bij (fun n _ => n+period s*5^w) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h) ?_
  · intro n hn
    obtain ⟨⟨t,ht,rfl⟩,hp⟩ := mem_segment.mp hn
    rw [add_right_comm]
    exact mem_segment.mpr ⟨⟨t,ht,rfl⟩,(he t).mpr hp⟩
  · intro n hn
    obtain ⟨⟨t,ht,rfl⟩,hp⟩ := mem_segment.mp hn
    exact ⟨_,mem_segment.mpr ⟨⟨t,ht,rfl⟩,(he t).mp hp⟩,by ring⟩

/-- Split into at most k pieces and add the two estimates at each split.
The size conclusion is also useful for unweighted counts. -/
theorem repeated_segments (hw : 1 ≤ w) (hws : w ≤ s) (hm : 2*s+w ≤ m)
    (hlo : Low s m τ) (g : ℕ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ M ≥ 2*s+w, Low s M τ → ∀ u ≤ 5^w,
      ‖∑ n ∈ segment s w M u τ, g n‖ ≤ R * (segment s w M (5^w) τ).card)
    (k : ℕ) (hT : T ≤ k*5^w) :
    (segment s w m T τ).card ≤ k * (segment s w m (5^w) τ).card ∧
    ‖∑ n ∈ segment s w m T τ, g n‖ ≤ k * (R * (segment s w m (5^w) τ).card) := by
  induction k generalizing m T with
  | zero =>
    have : T = 0 := by simpa using hT
    simp [this,segment,progression]
  | succ k ih =>
    rcases le_or_gt T (5^w) with ht|ht
    · exact ⟨(card_le_card (segment_mono ht)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)),(h m hm hlo T ht).trans
          (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos k))⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht.le
    have hu : u ≤ k*5^w := by rw [Nat.succ_mul] at hT; omega
    obtain ⟨H,_,hp⟩ := period_unit (show 0 < s by omega)
    have h₀ := (fixed_low hws (by omega : s+w ≤ m) hp (5^w)).mpr hlo
    obtain ⟨A⟩ := affine_exists hw hws (by omega : s+w ≤ m) hlo
    obtain ⟨hc,hh⟩ := ih (by omega) h₀ hu
    rw [A.next_card] at hc hh
    obtain ⟨he,hd⟩ := segment_split s w m (5^w) u τ
    rw [he,card_union_of_disjoint hd,sum_union hd]
    constructor
    · rw [Nat.succ_mul]
      omega
    refine (norm_add_le _ _).trans ((add_le_add (h m hm hlo _ le_rfl) hh).trans_eq ?_)
    push_cast
    ring

def Cancellation (w : ℕ) (E : Finset ℕ) (s : ℕ) (C : ℝ) :=
  ∀ (v b : ℕ) (U : ℤ), b ≤ w → v < b → w ≤ 3*(b-v) → ¬5 ∣ U →
    ‖∑ n ∈ E, phaseAt (2*s+b) (5^v*U) n‖ ≤ C * errorRate w * E.card

theorem segment_cancellation_of (hbound : QuadraticAt 1.001 gain) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s w m T : ℕ} {τ : ℤ}, 1 ≤ w → w ≤ s →
      2*s+w ≤ m → 5^w ≤ T → T ≤ 7*5^w → (segment s w m T τ).Nonempty →
      Cancellation w (segment s w m T τ) s C := by
  obtain ⟨C,hC,h⟩ := segment_bound_of hbound
  refine ⟨7*C,by positivity,?_⟩
  intro s w m T τ hw hws hm hl ht hn v b U hb hv hq hU
  have hlo := low_of_nonempty hw hws (by omega : s+w ≤ m) hn
  have he := errorRate_pos hw
  have hh := repeated_segments hw hws hm hlo (phaseAt (2*s+b) (5^v*U))
    (mul_pos hC he).le (fun _ hM hlo _ hu => h hw hws hM hu hb hv hq hU hlo) 7 ht
  have hc : ((segment s w m (5^w) τ).card:ℝ) ≤ (segment s w m T τ).card :=
    by exact_mod_cast card_le_card (segment_mono hl)
  refine hh.2.trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hC he).le]

theorem segment_cancellation :
    ∃ C : ℝ, 0 < C ∧ ∀ {s w m T : ℕ} {τ : ℤ}, 1 ≤ w → w ≤ s →
      2*s+w ≤ m → 5^w ≤ T → T ≤ 7*5^w → (segment s w m T τ).Nonempty →
      Cancellation w (segment s w m T τ) s C :=
  segment_cancellation_of sharp_quadratic

end EvenPowerDigits.Higher
