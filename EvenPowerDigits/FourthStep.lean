module

public import EvenPowerDigits.LinearStep

@[expose] public section


/-! A fourth-power form of the triangle inequality and one step of the
recursion for a set of frequencies with a common low digit. -/

namespace EvenPowerDigits

open Finset

private theorem weighted_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    (a*x+b*y)^2 ≤ (a+b)*(a*x^2+b*y^2) := by
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

private theorem weighted_fourth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    (a*x+b*y)^4 ≤ (a+b)^3*(a*x^4+b*y^4) := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (weighted_square ha hb x y) 2
  have h' := mul_le_mul_of_nonneg_left (weighted_square ha hb (x^2) (y^2)) (sq_nonneg (a+b))
  linarith only [h,h']

theorem fourth_sum {S : Finset ℕ} {u v : ℕ → ℝ} {M A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hu : ∑ x ∈ S, u x^4 ≤ M*A^4) (hv : ∑ x ∈ S, v x^4 ≤ M*B^4)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ x ∈ S, (p*u x+q*v x)^4 ≤ M*(p*A+q*B)^4 := by
  let a := p*A
  let b := q*B
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hu' : ∑ x ∈ S, (u x/A)^4 ≤ M := by
    simp_rw [div_pow, ← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr hu
  have hv' : ∑ x ∈ S, (v x/B)^4 ≤ M := by
    simp_rw [div_pow, ← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr hv
  calc
    _ ≤ ∑ x ∈ S, (a+b)^3 * (a*(u x/A)^4+b*(v x/B)^4) := by
      apply sum_le_sum
      intro x _
      have h := weighted_fourth ha hb (u x/A) (v x/B)
      rwa [show a*(u x/A) = p*u x by unfold a; field_simp,
        show b*(v x/B) = q*v x by unfold b; field_simp] at h
    _ ≤ (a+b)^3 * (a*M+b*M) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu' ha)
        (mul_le_mul_of_nonneg_left hv' hb)) (by positivity)
    _ = _ := by unfold a b; ring

def Child (j : ℕ) (S : Finset ℕ) (a : ℕ → ℤ) (z : ℤ) (L : ℕ → ℤ) : Prop :=
  ∀ x ∈ S, 10*L x+z ≡ a x [ZMOD 5^(j+1)]

theorem children {S : Finset ℕ} {a : ℕ → ℤ} {z : ℤ}
    (h : ∀ x ∈ S, a x ≡ z [ZMOD 5]) (j : ℕ) : ∃ L, Child j S a z L := by
  classical
  exact ⟨fun x => if hx : x ∈ S then (child_exists (h x hx) j).choose else 0,
    fun x hx => by dsimp; rw [dif_pos hx]; exact (child_exists (h x hx) j).choose_spec⟩

theorem Child.multiplicity {j : ℕ} {S : Finset ℕ} {a L : ℕ → ℤ} {z : ℤ}
    (hl : Child j S a z L) (hm : Multiplicity (j+1) S a) : Multiplicity j S L := by
  intro c
  apply le_trans _ (hm (10*c+z))
  apply card_le_card
  intro x hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,(hl x hx).symm.trans ?_⟩
  have h : (5:ℤ) * L x ≡ 5*c [ZMOD 5*5^j] := hc.mul_left'
  rw [pow_succ',show (10:ℤ) = 2*5 by decide, mul_assoc, mul_assoc 2 5 c]
  exact (h.mul_left 2).add_right z

theorem Child.residue {j d : ℕ} {S : Finset ℕ} {a L : ℕ → ℤ} {z b c : ℤ}
    (hl : Child j S a z L) (hd : d ≤ j) (ha : ∀ x ∈ S, a x ≡ b [ZMOD 5^(d+1)])
    (hc : 10*c+z ≡ b [ZMOD 5^(d+1)]) : ∀ x ∈ S, L x ≡ c [ZMOD 5^d] :=
  fun x hx => child_unique (((hl x hx).of_dvd (pow_dvd_pow _ (Nat.succ_le_succ hd))).trans
    ((ha x hx).trans hc.symm))

theorem fourth_step {j : ℕ} {S : Finset ℕ} {a L R : ℕ → ℤ} {z : ℤ}
    (U : ℕ → ℤ) (t : ℝ) (hl : Child j S a z L) (hr : Child j S a (z+5) R)
    {M A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : ∑ x ∈ S, linear j (U x) (L x) (translate z t) ^ 4 ≤ M*A^4)
    (hv : ∑ x ∈ S, linear j (U x) (R x) (translate (z+5) t) ^ 4 ≤ M*B^4) :
    ∑ x ∈ S, linear (j+1) (U x) (a x) t ^ 4 ≤
      (5/2)^4 * M * (|phi (translate z t)| * A + |phi (translate (z+5) t)| * B)^4 := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (fourth_sum hA hB hu hv (abs_nonneg _) (abs_nonneg _)) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_pow]
  exact pow_le_pow_left₀ (linear_nonneg _ _ _ _) (linear_step _ _ (hl x hx) (hr x hx)) _

end EvenPowerDigits
