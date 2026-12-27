import EvenPowerDigits.FourierTransfer

/-! The two norms on all lifts of a class. A bound on the number of
occurrences of each residue allows us to use a family of frequencies
without enumerating the residues in increasing order. -/

namespace EvenPowerDigits.Norms

open Finset Moment

variable {d k j K : ℕ} {S : Finset ℕ} {a L : ℕ → ℤ} {r z : ℤ}

def Repetitions (K j : ℕ) (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ c : ℤ, (S.filter fun x => a x ≡ c [ZMOD 5^j]).card ≤ K

theorem Repetitions.subset (hm : Repetitions K j S a) {T} (h : T ⊆ S) :
    Repetitions K j T a := fun c => (card_le_card (filter_subset_filter _ h)).trans (hm c)

theorem Repetitions.child (hm : Repetitions K (j+1) S a) (hl : Child j S a z L) :
    Repetitions K j S L := by
  intro c
  apply le_trans _ (hm (10*c+z))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,(hl x hx).symm.trans ?_⟩
  have h : (5:ℤ)*L x ≡ 5*c [ZMOD 5*5^j] := hc.mul_left'
  rw [pow_succ',show (10:ℤ) = 2*5 by decide, mul_assoc, mul_assoc 2 5 c]
  exact (h.mul_left 2).add_right z

def liftAt (d : ℕ) (r : ℤ) (y : ℕ) := r+5^d*y

theorem lift_congr (d : ℕ) (r : ℤ) (y : ℕ) : liftAt d r y ≡ r [ZMOD 5^d] := by
  unfold liftAt
  simp

theorem no_repetition (d k : ℕ) (r : ℤ) :
    Repetitions 1 (d+k) (range (5^k)) (liftAt d r) := by
  intro c
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  have h := h₁.trans h₂.symm
  rw [liftAt,liftAt,pow_add] at h
  have hc : (x:ℤ) ≡ y [ZMOD 5^k] := Int.ModEq.mul_left_cancel' (by positivity)
    (Int.ModEq.add_left_cancel (Int.ModEq.refl _) h)
  exact (show x ≡ y [MOD 5^k] by exact_mod_cast hc).eq_of_lt_of_lt
    (mem_range.mp hx) (mem_range.mp hy)

theorem all_lifts (d k : ℕ) (r z : ℤ) (h : z ≡ r [ZMOD 5^d]) :
    ∃ y ∈ range (5^k), z ≡ liftAt d r y [ZMOD 5^(d+k)] := by
  let f := fun _ : ℕ => (z-r)/5^d
  let y := bucket f k 0
  refine ⟨y,mem_range.mpr (bucket_lt _ _ _),?_⟩
  have he : r+5^d*f 0 = z := by
    unfold f
    rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp h.symm)]
    ring
  have hc : (5:ℤ)^d*f 0 ≡ 5^d*(y:ℤ) [ZMOD 5^d*5^k] := (bucket_congr f k 0).mul_left'
  rw [pow_add,liftAt]
  simpa only [he] using hc.add_left r

noncomputable def fourth (d k : ℕ) (r : ℤ) (t : ℝ) :=
  ∑ y ∈ range (5^k), H (d+k) (liftAt d r y) t ^ 4

theorem fourth_pos (d k : ℕ) (r : ℤ) (t : ℝ) : 0 < fourth d k r t :=
  sum_pos (fun _ _ => pow_pos (H_pos _ _ _) _) (nonempty_range_iff.mpr (by positivity))

theorem reindex (hm : Repetitions K (d+k) S a)
    (ha : ∀ x ∈ S, a x ≡ r [ZMOD 5^d]) (t : ℝ) :
    ∑ x ∈ S, H (d+k) (a x) t ^ 4 ≤ (K:ℝ)*fourth d k r t := by
  classical
  choose! f hf he using fun x hx => all_lifts d k r (a x) (ha x hx)
  rw [← sum_fiberwise_of_maps_to hf,fourth,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h (x) (hx : x ∈ S.filter (fun x => f x = y)) :
      a x ≡ liftAt d r y [ZMOD 5^(d+k)] := by
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    rw [← hy]
    exact he x hx
  have hc : (S.filter fun x => f x = y).card ≤ K := by
    refine le_trans (card_le_card ?_) (hm (liftAt d r y))
    exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,h x hx⟩
  rw [sum_congr rfl (g := fun _ => H (d+k) (liftAt d r y) t ^ 4)
    (fun x hx => by rw [H_congr (h x hx)]),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem fourth_upper (d k : ℕ) (r : ℤ) (t : ℝ) :
    fourth d k r t ≤ 5^k * (((6/5:ℝ)^(d+k))^4) := by
  apply le_trans (sum_le_sum (g := fun _ => ((6/5:ℝ)^(d+k))^4)
    (fun x _ => pow_le_pow_left₀ (H_pos _ _ _).le (H_elementary _ _ _) 4))
  simp

end EvenPowerDigits.Norms
