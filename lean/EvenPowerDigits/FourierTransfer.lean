import EvenPowerDigits.FourierStep
import EvenPowerDigits.Sup.Proof

/-! The two norm estimates in Lemma 3.2. Both calculations keep the
translate through the induction. -/

namespace EvenPowerDigits.Moment

open Finset

variable {d m j : ℕ} {ρ Λ : ℝ}

theorem branch_data {S : Finset ℕ} {a : ℕ → ℤ} {r b : ℕ} (hj : d+1 ≤ j)
    (ha : ∀ x ∈ S, a x ≡ (r:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)]) :
    ∃ L R : ℕ → ℤ,
      Child j S a (r%5:ℕ) L ∧ Child j S a ((r%5:ℕ)+5) R ∧
      (∀ x ∈ S, L x ≡ (nextIndex d r b 0 : ℤ) [ZMOD 5^(d+1)]) ∧
      (∀ x ∈ S, R x ≡ (nextIndex d r b 1 : ℤ) [ZMOD 5^(d+1)]) := by
  let z := r%5
  have h₀ (x) (hx : x ∈ S) : a x ≡ (z:ℤ) [ZMOD 5] := by
    have h := (ha x hx).of_dvd (dvd_pow_self _ (Nat.succ_ne_zero (d+1)))
    have hh : (r:ℤ)+5^(d+1)*b ≡ r [ZMOD 5] := by
      simpa using (Int.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_pow_self (5:ℤ) (Nat.succ_ne_zero d)) (b:ℤ))).add_left (r:ℤ)
    exact (h.trans hh).trans (by unfold z; rw [Int.natCast_emod]; exact (Int.mod_modEq _ _).symm)
  obtain ⟨L,hL⟩ := children h₀ j
  obtain ⟨R,hR⟩ := children (z := (z:ℤ)+5)
    (fun x hx => (h₀ x hx).trans (by simp [Int.ModEq])) j
  exact ⟨L,R,hL,hR,
    hL.residue hj ha (by simpa [z] using next_congr d r b (show 0 ≤ 1 by decide)),
    hR.residue hj ha (by simpa [z,add_assoc] using next_congr d r b (show 1 ≤ 1 by decide))⟩

private def Level (d m j : ℕ) (V : ℕ → ℕ → ℝ) (M : ℝ) (S : Finset ℕ) : Prop :=
  ∀ (a : ℕ → ℤ) (i r : ℕ) (t : ℝ), i < m → r < 5^(d+1) →
    cell m i t → Multiplicity j S a → (∀ x ∈ S, a x ≡ r [ZMOD 5^(d+1)]) →
      ∑ x ∈ S, H j (a x) t ^ 4 ≤ M * V i r ^ 4

private theorem lift_H {W : ℕ → ℝ} {V : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (henv : ∀ x < 10*m, ∀ t : ℝ, cell (10*m) x t → |phi t| ≤ W x)
    (hlow : ∀ i < m, ∀ a < 5^(d+1), 1 ≤ V i a)
    {S : Finset ℕ} (hj : d+1 ≤ j) (ih : Level d m j V M S)
    (a : ℕ → ℤ) (i r b : ℕ) (t : ℝ)
    (hi : i < m) (ht : cell m i t) (hm : Multiplicity (j+1) S a)
    (ha : ∀ x ∈ S, a x ≡ (r:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)]) :
    ∑ x ∈ S, H (j+1) (a x) t ^ 4 ≤ M * branch d m W V i r b ^ 4 := by
  let z := r%5
  let X := i+m*z
  let Y := i+m*(z+5)
  have hz : z < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨L,R,hL,hR,hl,hr⟩ := branch_data hj ha
  obtain ⟨hx,hx',hex,htx⟩ := child_cell ht hi (show z < 10 by omega)
  obtain ⟨hy,hy',hey,hty⟩ := child_cell ht hi (show z+5 < 10 by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at hey hty
  have h₀ := ih L _ _ _ hx' (next_lt d r b 0) htx (hL.multiplicity hm) hl
  have h₁ := ih R _ _ _ hy' (next_lt d r b 1) hty (hR.multiplicity hm) hr
  have hv := lt_of_lt_of_le zero_lt_one (hlow _ hx' _ (next_lt d r b 0))
  have hu := lt_of_lt_of_le zero_lt_one (hlow _ hy' _ (next_lt d r b 1))
  have hs := fourth_sum hv hu h₀ h₁ (abs_nonneg (phi (translate z t)))
    (abs_nonneg (phi (translate (z+5) t)))
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) (hs.trans ?_)
  · rw [H_step t (z := z) (by omega) (by omega) (hL x hx) (hR x hx)]
  · apply mul_le_mul_of_nonneg_left _ hM
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right (henv X hx _ hex) hv.le)
      (mul_le_mul_of_nonneg_right (henv Y hy _ hey) hu.le)

private noncomputable def initial (d : ℕ) : ℝ := 10 * ((6/5)^(d+1))^4

private theorem initial_pos (d : ℕ) : 0 < initial d := by unfold initial; positivity

private theorem small_H {V : ℕ → ℕ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hlow : ∀ i < m, ∀ a < 5^(d+1), 1 ≤ V i a) (hj : j ≤ d+1) (S : Finset ℕ) :
    Level d m j V (initial d * M) S := by
  intro a i r t hi hr _ hm ha
  have hcard : S.card ≤ 10 := by
    have hh := hm r
    rw [filter_eq_self.mpr (fun x hx => (ha x hx).of_dvd (pow_dvd_pow _ hj))] at hh
    exact hh
  calc
    _ ≤ ∑ _x ∈ S, ((6/5:ℝ)^(d+1))^4 := by
      exact sum_le_sum fun x _ => pow_le_pow_left₀ (H_pos _ _ _).le
        ((H_elementary _ _ _).trans (pow_le_pow_right₀ (by norm_num) hj)) 4
    _ ≤ initial d := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := (le_mul_of_one_le_right (initial_pos d).le hM).trans
      (le_mul_of_one_le_right (mul_nonneg (initial_pos d).le (by linarith))
        (one_le_pow₀ (hlow i hi r hr)))

private theorem fourth_levels (p : Witness d m ρ) (j : ℕ) (S : Finset ℕ) :
    Level d m j p.V (initial d * ρ^j) S := by
  induction j generalizing S with
  | zero => exact small_H (by simp) p.lower (by omega) _
  | succ j ih =>
    by_cases hj : j+1 ≤ d+1
    · exact small_H (one_le_pow₀ p.rate) p.lower hj _
    intro a i r t hi hr ht hm ha
    obtain ⟨f,hf,he⟩ := split_lift ha
    have hc : 0 ≤ initial d * ρ^j := by have := initial_pos d; have := p.rate; positivity
    rw [← sum_fiberwise_of_maps_to hf, pow_succ,← mul_assoc,mul_assoc _ ρ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.step i hi r hr) hc)
    rw [mul_sum]
    refine sum_le_sum (fun b _ => lift_H hc p.envelope p.lower (by omega) (ih _) a i r b t hi ht
      (subset_mult hm (filter_subset _ _)) ?_)
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rw [← hb]
    exact he x hx

theorem H_fourth (p : Witness d m ρ) :
    ∃ D : ℝ, 0 < D ∧ ∀ j (S : Finset ℕ) (a : ℕ → ℤ) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      Multiplicity j S a → ∑ x ∈ S, H j (a x) t ^ 4 ≤ D * ρ^j := by
  let D := (5:ℝ)^(d+1) * initial d * 4294967296^4
  have hc := initial_pos d
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro j S a t ht hm
  obtain ⟨i,hi,ht'⟩ := locate p.size ht
  have hf : ∀ x ∈ S, bucket a (d+1) x ∈ range (5^(d+1)) :=
    fun x _ => mem_range.mpr (bucket_lt _ _ _)
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _r ∈ range (5^(d+1)), initial d * ρ^j * 4294967296^4 := by
      refine sum_le_sum (fun r hr => ?_)
      have h := mem_range.mp hr
      have hp := p.lower _ hi _ h
      refine (fourth_levels p j _ a i r t hi h ht'
        (subset_mult hm (filter_subset _ _)) ?_).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (p.upper i hi r h) 4)
            (by have := p.rate; positivity))
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact bucket_congr _ _ _
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold D
      push_cast
      ring

theorem MaxWitness.branch_nonneg (p : MaxWitness d m Λ) {i : ℕ} (hi : i < m) (r b : ℕ) :
    0 ≤ branch d m p.W p.V i r b := by
  have hcell : cell m i ((i:ℝ)/m) := by
    have := p.size
    unfold cell
    rw [mul_div_cancel₀ _ (by positivity)]
    simp
  have hz : r%5 < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨hx,hx',hex,_⟩ := child_cell hcell hi (show r%5 < 10 by omega)
  obtain ⟨hy,hy',hey,_⟩ := child_cell hcell hi (show r%5+5 < 10 by omega)
  exact add_nonneg
    (mul_nonneg ((abs_nonneg _).trans (p.envelope _ hx _ hex))
      (zero_le_one.trans (p.lower _ hx' _ (next_lt d r b 0))))
    (mul_nonneg ((abs_nonneg _).trans (p.envelope _ hy _ hey))
      (zero_le_one.trans (p.lower _ hy' _ (next_lt d r b 1))))

private theorem sup_levels (p : MaxWitness d m Λ) (j : ℕ) :
    Level d m j p.V (initial d * (Λ^j)^4) {0} := by
  induction j with
  | zero => exact small_H (by simp) p.lower (by omega) _
  | succ j ih =>
    by_cases hj : j+1 ≤ d+1
    · exact small_H (one_le_pow₀ (one_le_pow₀ p.rate)) p.lower hj _
    intro a i r t hi hr ht hm ha
    obtain ⟨f,hf,he⟩ := split_lift ha
    have hc : 0 ≤ initial d * (Λ^j)^4 := by have := initial_pos d; positivity
    have hb := mem_range.mp (hf 0 (mem_singleton_self _))
    have hh := lift_H hc p.envelope p.lower (j := j) (by omega) ih a i r (f 0) t hi ht hm
      (by simpa using he 0 (mem_singleton_self 0))
    refine hh.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (p.branch_nonneg hi r (f 0)) (p.step i hi r hr _ hb) _) hc).trans_eq ?_)
    rw [pow_succ]
    ring

theorem H_sup (p : MaxWitness d m Λ) : ∃ C : ℝ, 0 < C ∧
    ∀ j a t, t ∈ Set.Icc (0:ℝ) 1 → H j a t ≤ C * Λ^j := by
  let C := (10:ℝ) * (6/5)^(d+1) * 4294967296
  refine ⟨C,by unfold C; positivity,?_⟩
  intro j a t ht
  obtain ⟨i,hi,ht'⟩ := locate p.size ht
  let f := fun _ : ℕ => a
  let r := bucket f (d+1) 0
  have hr : r < 5^(d+1) := bucket_lt _ _ _
  have hm : Multiplicity j {0} f := fun _ =>
    (card_filter_le _ _).trans (by simp)
  have he := sup_levels p j f i r t hi hr ht' hm (by
    simp only [mem_singleton, forall_eq]
    exact bucket_congr f (d+1) 0)
  rw [sum_singleton] at he
  have hv := p.lower i hi r hr
  have hl := p.rate
  have hc : 0 ≤ initial d * (Λ^j)^4 := by have := initial_pos d; positivity
  apply (pow_le_pow_iff_left₀ (H_pos j a t).le (by unfold C; positivity)
    (show (4:ℕ) ≠ 0 by decide)).mp
  refine he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans hv) (p.upper i hi r hr) 4) hc).trans ?_)
  unfold initial C
  have hh : (10:ℝ) ≤ 10^4 := by norm_num
  rw [mul_pow _ (Λ^j),mul_pow _ 4294967296,mul_pow (10:ℝ)]
  calc
    _ = 10 * ((6/5:ℝ)^(d+1))^4 * 4294967296^4 * (Λ^j)^4 := by ring
    _ ≤ _ := by gcongr

end EvenPowerDigits.Moment
