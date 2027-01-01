module

public import EvenPowerDigits.Cells

@[expose] public section


/-! A finite positive vector on shift intervals and residues implies the
fourth-moment estimate for every length. -/

namespace EvenPowerDigits.Moment

open Finset

noncomputable def branch (d m : ℕ) (W : ℕ → ℝ) (V : ℕ → ℕ → ℝ) (i a b : ℕ) :=
  let x := i + m * (a%5)
  let y := i + m * (a%5+5)
  W x * V (x/10) (nextIndex d a b 0) + W y * V (y/10) (nextIndex d a b 1)

structure Witness (d m : ℕ) (ρ : ℝ) where
  W : ℕ → ℝ
  V : ℕ → ℕ → ℝ
  size : 0 < m
  rate : 1 ≤ ρ
  envelope : ∀ x < 10*m, ∀ t : ℝ, cell (10*m) x t → |phi t| ≤ W x
  lower : ∀ i < m, ∀ a < 5^(d+1), 1 ≤ V i a
  upper : ∀ i < m, ∀ a < 5^(d+1), V i a ≤ 4294967296
  step : ∀ i < m, ∀ a < 5^(d+1),
    (∑ b ∈ range 5, branch d m W V i a b ^ 4) ≤ ρ * V i a ^ 4

variable {d m : ℕ} {ρ : ℝ}

noncomputable def factor (d j : ℕ) (ρ : ℝ) :=
  10 * ((10:ℝ)^(d+1))^4 * ((5/2)^j)^4 * ρ^j

theorem factor_succ (d j : ℕ) (ρ : ℝ) :
    factor d (j+1) ρ = (5/2)^4 * factor d j ρ * ρ := by
  unfold factor
  rw [pow_succ _ j, pow_succ ρ j]
  ring

theorem factor_pos (d j : ℕ) (hr : 1 ≤ ρ) : 0 < factor d j ρ := by
  have : 0 < ρ := by linarith
  unfold factor
  positivity

theorem subset_mult {j : ℕ} {S T : Finset ℕ} {a : ℕ → ℤ}
    (hm : Multiplicity j S a) (h : T ⊆ S) : Multiplicity j T a :=
  fun c => le_trans (card_le_card (filter_subset_filter _ h)) (hm c)

def AtLevel (p : Witness d m ρ) (j : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (a U : ℕ → ℤ) (i r : ℕ) (t : ℝ), i < m → r < 5^(d+1) →
    cell m i t → Multiplicity j S a → (∀ x ∈ S, a x ≡ r [ZMOD 5^(d+1)]) →
      ∑ x ∈ S, linear j (U x) (a x) t ^ 4 ≤ factor d j ρ * p.V i r ^ 4

theorem small (p : Witness d m ρ) {j : ℕ} (hj : j ≤ d+1) : AtLevel p j := by
  intro S a U i r t hi hr _ hm ha
  have hcard : S.card ≤ 10 := by
    have hh := hm r
    rw [filter_eq_self.mpr (fun x hx => (ha x hx).of_dvd (pow_dvd_pow _ hj))] at hh
    exact hh
  have h (x : ℕ) : linear j (U x) (a x) t ≤ 10^(d+1) := by
    unfold linear
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, sum_const, nsmul_eq_mul, mul_one]
    have hc : (fiber j (U x)).card ≤ 10^j := by
      exact (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
    exact_mod_cast hc.trans (pow_le_pow_right₀ (by decide : 1 ≤ (10:ℕ)) hj)
  calc
    _ ≤ ∑ _x ∈ S, ((10:ℝ)^(d+1))^4 :=
      sum_le_sum (fun x _ => pow_le_pow_left₀ (linear_nonneg _ _ _ _) (h x) _)
    _ ≤ 10 * ((10:ℝ)^(d+1))^4 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := by
      unfold factor
      exact (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ p.rate)).trans
          (le_mul_of_one_le_right (by have := p.rate; positivity) (one_le_pow₀ (p.lower i hi r hr))))

theorem lift_bound (p : Witness d m ρ) {j : ℕ} (hj : d+1 ≤ j) (ih : AtLevel p j)
    (S : Finset ℕ) (a U : ℕ → ℤ) (i r b : ℕ) (t : ℝ)
    (hi : i < m) (ht : cell m i t) (hm : Multiplicity (j+1) S a)
    (ha : ∀ x ∈ S, a x ≡ (r:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)]) :
    ∑ x ∈ S, linear (j+1) (U x) (a x) t ^ 4 ≤
      (5/2)^4 * factor d j ρ * branch d m p.W p.V i r b ^ 4 := by
  let z := r%5
  let X := i+m*z
  let Y := i+m*(z+5)
  have hz : z < 5 := Nat.mod_lt _ (by decide)
  have h₀ (x) (hx : x ∈ S) : a x ≡ (z:ℤ) [ZMOD 5] := by
    have h := (ha x hx).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero (d+1)))
    have hh : (r:ℤ)+5^(d+1)*b ≡ r [ZMOD 5] := by
      simpa using (Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_pow_self (5:ℤ) (Nat.succ_ne_zero d)) (b:ℤ))).add_left (r:ℤ)
    exact (h.trans hh).trans (by unfold z; rw [Int.natCast_emod]; exact (Int.mod_modEq _ _).symm)
  obtain ⟨L,hL⟩ := children h₀ j
  obtain ⟨R,hR⟩ := children (z := (z:ℤ)+5)
    (fun x hx => (h₀ x hx).trans (by simp [Int.ModEq])) j
  obtain ⟨hx,hx',hex,htx⟩ := child_cell ht hi (show z < 10 by omega)
  obtain ⟨hy,hy',hey,hty⟩ := child_cell ht hi (show z+5 < 10 by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at hey hty
  have hL' := ih S L U _ _ _ hx' (next_lt d r b 0) htx (hL.multiplicity hm)
    (hL.residue hj ha (by simpa [z] using next_congr d r b (show 0 ≤ 1 by decide)))
  have hR' := ih S R U _ _ _ hy' (next_lt d r b 1) hty (hR.multiplicity hm)
    (hR.residue hj ha (by simpa [z,add_assoc] using next_congr d r b (show 1 ≤ 1 by decide)))
  have hv := p.lower _ hx' _ (next_lt d r b 0)
  have hu := p.lower _ hy' _ (next_lt d r b 1)
  have hv' := lt_of_lt_of_le zero_lt_one hv
  have hu' := lt_of_lt_of_le zero_lt_one hu
  refine (fourth_step U t hL hR hv' hu' hL' hR').trans ?_
  have hpos := factor_pos d j p.rate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (p.envelope X hx _ hex) hv'.le)
    (mul_le_mul_of_nonneg_right (p.envelope Y hy _ hey) hu'.le)


theorem all_levels (p : Witness d m ρ) (j : ℕ) : AtLevel p j := by
  induction j with
  | zero => exact small p (by omega)
  | succ j ih =>
    by_cases hj : j+1 ≤ d+1
    · exact small p hj
    intro S a U i r t hi hr ht hm ha
    obtain ⟨f,hf,he⟩ := split_lift ha
    rw [← sum_fiberwise_of_maps_to hf, factor_succ, mul_assoc _ ρ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.step i hi r hr)
      (by have := factor_pos d j p.rate; positivity))
    rw [mul_sum]
    refine sum_le_sum (fun b _ => lift_bound p (by omega) ih _ a U i r b t hi ht
      (subset_mult hm (filter_subset _ _)) ?_)
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← hb]
    exact he x hx

noncomputable def fourthConstant (d : ℕ) :=
  (5:ℝ)^(d+1) * (10 * ((10:ℝ)^(d+1))^4) * 4294967296^4

theorem fourth_with (p : Witness d m ρ) : FourthWith ρ (fourthConstant d) := by
  intro j S a U t ht hm
  obtain ⟨i,hi,ht'⟩ := locate p.size ht
  have hf : ∀ x ∈ S, bucket a (d+1) x ∈ range (5^(d+1)) :=
    fun x _ => mem_range.mpr (bucket_lt _ _ _)
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _r ∈ range (5^(d+1)), factor d j ρ * 4294967296^4 := by
      refine sum_le_sum (fun r hr => ?_)
      have h := mem_range.mp hr
      have hp := p.lower _ hi _ h
      refine (all_levels p j _ a U i r t hi h ht'
        (subset_mult hm (filter_subset _ _)) ?_).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (p.upper i hi r h) 4)
            (factor_pos d j p.rate).le)
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact bucket_congr _ _ _
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold fourthConstant factor
      push_cast
      ring

theorem fourth_of_witness (p : Witness d m ρ) : FourthMoment ρ :=
  ⟨fourthConstant d, by unfold fourthConstant; positivity, fourth_with p⟩

end EvenPowerDigits.Moment
