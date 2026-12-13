import EvenPowerDigits.Polynomial

/-! Group the nonconstant terms by the first nonzero base-100 digit.
The cosine product identity keeps the phase arbitrary and avoids giving
names to all 17^h coefficients of a product. -/

namespace EvenPowerDigits

open Finset Filter

/-- After removing i zero digits, the remaining frequency has at most one factor of 5. -/
def InGroup (i : ℕ) (F : ℤ) : Prop :=
  ∃ z : ℤ, ¬ 25 ∣ z ∧ F = 100^i * z

theorem InGroup.extend {i j : ℕ} {F : ℤ} (hf : InGroup i F) (hij : i < j) (d : ℤ) :
    InGroup i (F + 100^j * d) := by
  obtain ⟨z,hz,rfl⟩ := hf
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hij)
  refine ⟨z + 100 * (100^k * d), by omega, ?_⟩
  rw [hk, pow_add, pow_succ]
  ring

namespace Fourier

noncomputable def twist (A : Finset ℕ) (x : ℕ → ℝ) (j r : ℕ) (F : ℤ) (t : ℝ) :=
  ∑ m ∈ A, Real.cos (2 * Real.pi * F * x m + t) *
    testProduct digitPolynomial r (100^j * x m)

private noncomputable def offset (k : Fin 8) := 2 * Real.pi * frequency k * (89/400)

private theorem pair (x t : ℝ) (j : ℕ) (F : ℤ) (k : Fin 8) :
    Real.cos (2 * Real.pi * ((F + 100^j * (frequency k : ℤ) : ℤ) : ℝ) * x + (t - offset k)) +
    Real.cos (2 * Real.pi * ((F + 100^j * -(frequency k : ℤ) : ℤ) : ℝ) * x + (t + offset k)) =
    2 * Real.cos (2 * Real.pi * F * x + t) *
      Real.cos (2 * Real.pi * frequency k * (100^j * x - 89/400)) := by
  rw [Real.cos_add_cos]
  unfold offset
  push_cast
  congr 2
  · congr 1
    ring
  · ring

private theorem next_product (j r : ℕ) (x : ℝ) :
    testProduct digitPolynomial (r+1) (100^j * x) =
    testProduct digitPolynomial r (100^(j+1) * x) * digitPolynomial (100^j * x) := by
  unfold testProduct
  rw [prod_range_succ', pow_zero, one_mul]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ, pow_succ]
  ring_nf

theorem twist_next (A : Finset ℕ) (x : ℕ → ℝ) (j r : ℕ) (F : ℤ) (t : ℝ) :
    twist A x j (r+1) F t = twist A x (j+1) r F t +
      ∑ k : Fin 8, ((coefficient k : ℝ) / 2000) *
        (twist A x (j+1) r (F + 100^j * (frequency k : ℤ)) (t - offset k) +
         twist A x (j+1) r (F + 100^j * -(frequency k : ℤ)) (t + offset k)) := by
  unfold twist
  simp_rw [← sum_add_distrib, mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 8))), ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [next_product]
  simp_rw [← add_mul, pair]
  conv => lhs; rhs; rhs; unfold digitPolynomial
  rw [mul_add, mul_one, mul_add]
  congr 1
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum, sum_div]
  apply sum_congr rfl
  intro k _
  ring


variable {A : Finset ℕ} {x : ℕ → ℝ} {M : ℝ} {i j r : ℕ} {F : ℤ}

private theorem twist_step (t : ℝ)
    (hs : ∀ k : Fin 8, ∀ u : ℝ,
      |twist A x (j+1) r (F + 100^j * (frequency k : ℤ)) u| ≤ M ∧
      |twist A x (j+1) r (F + 100^j * -(frequency k : ℤ)) u| ≤ M) :
    |twist A x j (r+1) F t - twist A x (j+1) r F t| ≤ 2.295 * M := by
  rw [twist_next, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hmass : (∑ k : Fin 8, ((coefficient k).natAbs : ℝ)) = 2295 := by
    linarith only [coefficient_mass]
  have he : (2.295:ℝ) * M = ∑ k : Fin 8, ((coefficient k).natAbs : ℝ) / 2000 * (M+M) := by
    rw [← sum_mul, ← sum_div, hmass]
    ring
  rw [he]
  refine sum_le_sum (fun k _ => ?_)
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2000), Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hs k _).1 (hs k _).2)) (by positivity)

/-- Once the first nonzero digit has been read, each later factor costs
at most its full Fourier mass. -/
theorem twist_bound (hs : ∀ f : ℤ, InGroup i f → ∀ u : ℝ,
    |∑ m ∈ A, Real.cos (2 * Real.pi * f * x m + u)| ≤ M)
    (hij : i < j) (hf : InGroup i F) (t : ℝ) :
    |twist A x j r F t| ≤ 3.295^r * M := by
  induction r generalizing j F t with
  | zero => simpa [twist, testProduct] using hs F hf t
  | succ r ih =>
    have h := twist_step (A := A) (x := x) (F := F) (j := j) (r := r)
      (M := 3.295^r * M) t (fun k u =>
        ⟨ih (by omega) (hf.extend hij _) u, ih (by omega) (hf.extend hij _) u⟩)
    have h₀ := ih (j := j+1) (by omega) hf t
    have hab := abs_sub_le (twist A x j (r+1) F t) (twist A x (j+1) r F t) 0
    rw [sub_zero, sub_zero] at hab
    rw [pow_succ]
    linarith

/-- Bounding each group by M·2^i suffices. The inductive step uses
2·2 + 2.295 ≤ 2·3.295, absorbing the whole geometric sum. -/
theorem product_error (hm : 0 ≤ M) (hs : ∀ i < j+r, ∀ f : ℤ, InGroup i f → ∀ u : ℝ,
    |∑ m ∈ A, Real.cos (2 * Real.pi * f * x m + u)| ≤ M * 2^i) :
    |twist A x j r 0 0 - A.card| ≤ 2 * 3.295^r * (M * 2^j) := by
  induction r generalizing j with
  | zero =>
    simp [twist, testProduct]
    positivity
  | succ r ih =>
    have h₀ := ih (j := j+1) (by rw [show j+1+r = j+(r+1) by omega]; exact hs)
    have h := twist_step (A := A) (x := x) (F := 0) (j := j) (r := r)
        (M := 3.295^r * (M * 2^j)) 0 (by
      intro k u
      have hb {f : ℤ} := twist_bound (F := f) (r := r) (hs j (by omega))
        (show j < j+1 by omega)
      have hd := frequency_tail k 0
      simp only [mul_zero, add_zero] at hd
      exact ⟨hb ⟨_,hd.1,zero_add _⟩ u, hb ⟨_,hd.2,zero_add _⟩ u⟩)
    refine (abs_sub_le _ (twist A x (j+1) r 0 0) _).trans ((add_le_add h h₀).trans ?_)
    rw [pow_succ, pow_succ]
    have hn : 0 ≤ (3.295:ℝ)^r * (M * 2^j) := by positivity
    linarith only [hn]


end Fourier

/-- Uniform cancellation at individual frequencies. The free angle u absorbs
any constant translation of the phase. This sum contains no digit test factors. -/
def FrequencyBound (height : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    ∀ i < height (l+1), ∀ F : ℤ, InGroup i F → ∀ u : ℝ,
      |∑ m ∈ lowerClass l τ a,
          Real.cos (2 * Real.pi * F * (2^m / 10^topIndex (l+1)) + u)| ≤
        C * (lowerClass l τ a).card / 3.295^(height (l+1)) * 2^i

theorem testSum_of_frequency {height : ℕ → ℕ} (hs : FrequencyBound height) :
    TestSumBound digitPolynomial height := by
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨1 + 2*C, by positivity, ?_⟩
  filter_upwards [h] with l hl
  intro τ a ha
  let A := lowerClass l τ a
  let r := height (l+1)
  let x := fun m : ℕ => ((2:ℝ)^m - τ) / 10^topIndex (l+1)
  let M := C * A.card / (3.295:ℝ)^r
  have he := Fourier.product_error (A := A) (x := x) (j := 0) (r := r)
    (M := M) (by unfold M; positivity) (by
      rw [zero_add]
      intro i hi F hf u
      apply le_trans _ (hl τ a ha i hi F hf (u - 2*Real.pi*F*((τ:ℝ)/10^topIndex (l+1))))
      apply le_of_eq
      congr 1
      refine sum_congr rfl (fun m _ => ?_)
      unfold x
      congr 1
      ring)
  have he' : Fourier.twist A x 0 r 0 0 = ∑ m ∈ A, classTest digitPolynomial height l τ m := by
    simp [Fourier.twist, classTest, x, r]
  rw [he', pow_zero, mul_one, show 2 * 3.295^r * M = 2 * C * A.card by
    unfold M; field_simp] at he
  change (∑ m ∈ A, classTest digitPolynomial height l τ m) ≤ (1+2*C) * A.card
  linarith only [(abs_le.mp he).2]

end EvenPowerDigits
