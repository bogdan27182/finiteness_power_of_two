module

public import CountingV3.Blocks
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! Initial blocks. The two normalized majorants represent the main
term after completion and the absolute projected error, respectively.
They are chosen before the level set. -/
namespace CountingV3
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1200000

def Moment {l : ℕ} (T : Finset (ZMod (5^l))) (u : ℝ) (g : ZMod (5^l) → ℝ) :=
  (∀ a, 0 ≤ g a) ∧ (∑ a ∈ T, (g a)^u) ≤ (5:ℝ)^l

def Initial {l : ℕ} (T : Finset (ZMod (5^l))) (M u : ℝ) : Prop :=
  ∀ k ≤ l, ∀ J C : ℕ, ¬5 ∣ C → ∀ x : ℝ,
    ∃ g t : ZMod (5^l) → ℝ, Moment T u g ∧ Moment T 2 t ∧
      ∀ P ⊆ T, partialSum l (l+k) J C x P ≤ M / 5^l *
        (exp (((l:ℝ)+k)*log 3.95541) * (∑ a ∈ P, g a) +
          if k = 0 then 0 else
            exp (((l:ℝ)-k)*log 3.27045 + k*(log 3.95541 + log 4.7163)) * ∑ a ∈ P, t a)

theorem moment_on_part {l : ℕ} {P T : Finset (ZMod (5^l))} (hp : P ⊆ T)
    {u z : ℝ} (hu : 1 < u) {g : ZMod (5^l) → ℝ} (hg : Moment T u g)
    (hc : (P.card:ℝ) ≤ 5^l * exp (-z)) :
    ∑ a ∈ P, g a ≤ 5^l * exp (-(1-1/u)*z) := by
  let w := 1-1/u
  have hw : 0 ≤ w := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < u)).mpr (by linarith))
  have he : 1/u.conjExponent = w := by
    have h := (Real.HolderConjugate.conjExponent hu).inv_add_inv_eq_one
    unfold w
    simp only [one_div]
    linarith only [h]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg P (Real.HolderConjugate.conjExponent hu)
    (f := g) (g := fun _ => 1) (fun a _ => hg.1 a) (fun _ _ => zero_le_one)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul,he] at h
  have hb : ∑ a ∈ P, g a ^ u ≤ (5:ℝ)^l :=
    (sum_le_sum_of_subset_of_nonneg hp (fun a _ _ => Real.rpow_nonneg (hg.1 a) _)).trans hg.2
  refine h.trans ((mul_le_mul (Real.rpow_le_rpow
    (sum_nonneg fun a _ => Real.rpow_nonneg (hg.1 a) u) hb
      (one_div_nonneg.mpr (by linarith) : (0:ℝ) ≤ 1/u))
      (Real.rpow_le_rpow (by positivity) hc hw) (by positivity) (by positivity)).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc,← Real.rpow_add (by positivity),
    show 1/u+w = 1 by unfold w; ring,Real.rpow_one,← exp_mul]
  exact le_of_eq (by unfold w; ring_nf)

theorem first_on_part {l : ℕ} {P T : Finset (ZMod (5^l))} (hp : P ⊆ T)
    {M u y : ℝ} (hm : 0 < M) (hu : 1 < u) (hf : Initial T M u)
    (hc : (P.card:ℝ) ≤ 5^l * exp (-(y*l))) :
    FirstBound P M u y := by
  intro k hk J C hC x
  obtain ⟨g,t,hg,ht,h⟩ := hf k hk J C hC x
  refine (h P hp).trans ?_
  have h₁ := moment_on_part hp hu hg hc
  have h₂ := moment_on_part hp (by norm_num) ht hc
  have main : exp (((l:ℝ)+k)*log 3.95541) * (∑ a ∈ P, g a) ≤ 5^l * exp (firstLog l k u y) := by
    refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm,← exp_add]
    unfold firstLog
    ring_nf
  have err : (if k = 0 then 0 else
        exp (((l:ℝ)-k)*log 3.27045 + k*(log 3.95541 + log 4.7163)) * ∑ a ∈ P, t a) ≤
      5^l * (if k = 0 then 0 else exp (errorLog l k y)) := by
    split
    · simp
    · refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm,← exp_add]
      unfold errorLog
      ring_nf
  refine (mul_le_mul_of_nonneg_left (add_le_add main err) (by positivity : (0:ℝ) ≤ M / 5^l)).trans ?_
  rw [← mul_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end
end CountingV3
