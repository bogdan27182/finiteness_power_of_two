import EvenPowerDigits.Norm.Suprema

namespace EvenPowerDigits.Norms

open Finset Moment

variable {d k m i r b : ℕ} {S : Finset ℕ} {a : ℕ → ℤ} {W : ℕ → ℝ} {t : ℝ}

def Covers (m : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ x < 10*m, ∀ t : ℝ, cell (10*m) x t → |phi t| ≤ W x

theorem Covers.nonneg (hc : Covers m W) {x : ℕ} (hx : x < 10*m) : 0 ≤ W x :=
  (abs_nonneg _).trans (hc x hx _ (cell_mem hx))

noncomputable def E₄ (d k m : ℕ) (i r : ℕ) := E (d+1) k m i r
noncomputable def Emax (d k m : ℕ) (i r : ℕ) := P (d+1) k m i r

theorem family_le (ht : cell m i t) (hm : Repetitions 1 (d+1+k) S a)
    (ha : ∀ x ∈ S, a x ≡ r [ZMOD 5^(d+1)]) :
    ∑ x ∈ S, H (d+1+k) (a x) t ^ 4 ≤ 1 * E₄ d k m i r ^ 4 := by
  refine (reindex hm ha t).trans ?_
  simpa [E₄] using fourth_le_E ht (d+1) k r

theorem branch_fourth (hc : Covers m W) (hi : i < m) (ht : cell m i t)
    (hm : Repetitions 1 (d+1+k+1) S a)
    (ha : ∀ x ∈ S, a x ≡ (r:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)]) :
    ∑ x ∈ S, H (d+1+k+1) (a x) t ^ 4 ≤ branch d m W (E₄ d k m) i r b ^ 4 := by
  let z := r%5
  let X := i+m*z
  let Y := i+m*(z+5)
  have hz : z < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨L,R,hL,hR,hl,hr⟩ := branch_data (show d+1 ≤ d+1+k by omega) ha
  obtain ⟨hx,hx',hex,htx⟩ := child_cell ht hi (show z < 10 by omega)
  obtain ⟨hy,hy',hey,hty⟩ := child_cell ht hi (show z+5 < 10 by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hey hty
  have h₀ := family_le htx (hm.child hL) hl
  have h₁ := family_le hty (hm.child hR) hr
  have hv : 0 < E₄ d k m (X/10) (nextIndex d r b 0) := E_pos hx' _ _ _
  have hu : 0 < E₄ d k m (Y/10) (nextIndex d r b 1) := E_pos hy' _ _ _
  have hs := fourth_sum hv hu h₀ h₁ (abs_nonneg (phi (translate z t)))
    (abs_nonneg (phi (translate (z+5) t)))
  rw [one_mul] at hs
  refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_)) (hs.trans ?_)
  · rw [H_step t (z := z) (by omega) (by omega) (hL x hx) (hR x hx)]
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (hc X hx _ hex) hv.le)
    (mul_le_mul_of_nonneg_right (hc Y hy _ hey) hu.le)

theorem branch_peak (hc : Covers m W) (hi : i < m) (ht : cell m i t)
    {z' : ℤ} (ha : z' ≡ (r:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)]) (k : ℕ) :
    H (d+1+k+1) z' t ≤ branch d m W (Emax d k m) i r b := by
  let z := r%5
  let X := i+m*z
  let Y := i+m*(z+5)
  have hz : z < 5 := Nat.mod_lt _ (by decide)
  have h (x : ℕ) (_ : x ∈ ({0} : Finset ℕ)) := ha
  obtain ⟨L,R,hL,hR,hl,hr⟩ := branch_data (a := fun _ => z') (show d+1 ≤ d+1+k by omega) h
  obtain ⟨hx,_,hex,htx⟩ := child_cell ht hi (show z < 10 by omega)
  obtain ⟨hy,_,hey,hty⟩ := child_cell ht hi (show z+5 < 10 by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hey hty
  have h₀ := H_le_P htx (hl 0 (by simp)) k
  have h₁ := H_le_P hty (hr 0 (by simp)) k
  rw [H_step t (z := z) (by omega) (by omega) (hL 0 (by simp)) (hR 0 (by simp))]
  exact add_le_add (mul_le_mul (hc X hx _ hex) h₀ (H_pos _ _ _).le (hc.nonneg hx))
    (mul_le_mul (hc Y hy _ hey) h₁ (H_pos _ _ _).le (hc.nonneg hy))

end EvenPowerDigits.Norms
