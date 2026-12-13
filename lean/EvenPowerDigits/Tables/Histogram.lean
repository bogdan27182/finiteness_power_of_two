import EvenPowerDigits.Tables.Middle

/-! Each coordinate of the computed histogram counts precisely the
residue classes of Section 8, including the root as depth 0. -/

namespace EvenPowerDigits.Search.Table

open Finset Lift

variable {N j k e a g ℓ d : ℕ}

theorem branch_iff (hj : 0 < j) (hj' : j < 80) (he : Node N j e)
    (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period j [MOD modulus]) (hd : d < 5) :
    Node N (j+1) (e + period j*d) ↔
      a*g^d % modulus / 10^j % 10 < 5 ∧ e + period j*d ≤ N := by
  rw [he.lift hj hd,digit_R hj' (mul_step ha hg d)]

theorem before_spec (hN : N ≤ 10^21) (hl : ℓ ≤ 80)
    (hj : 0 < j) (hs : j+k = 19) (he : Node N j e)
    (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period j [MOD modulus]) :
    Accum ℓ (before N k e (period j) a g (10^j)) (tally N ℓ j e) := by
  induction k generalizing j e a g with
  | zero =>
    simp only [add_zero] at hs
    subst j
    simp only [before]
    exact middle_spec (u := 0) (p := 1) hN he.cap ha hg hl (by decide)
      (by decide) he (by simp) (by simp) (Slope.start ha hg)
  | succ k ih =>
    rw [he.split hj]
    simp only [before,show 19-(k+1)=j by omega]
    apply (bump_spec ℓ j).then_do
    apply each_spec
    intro d hd
    have ht := branch_iff hj (by omega) he ha hg hd
    by_cases hc : Node N (j+1) (e + period j*d)
    · simp only [if_pos (ht.mp hc),mul_comm 5 (period j),← P_next hj,← pow_succ]
      exact ih (by omega) (by omega) hc (mul_step ha hg d) (pow_step hj hg)
    simp only [if_neg (mt ht.mpr hc),tally_invalid (Nat.succ_pos _) hc]
    exact Accum.same _

theorem plant_spec (hN : N ≤ 10^21) (hl : ℓ ≤ 80)
    (hj : 0 < j) (hs : j+k = 7) (he : Node N j e)
    (ha : a ≡ 2^(e + period 80) [MOD modulus])
    (hg : g ≡ 2^period j [MOD modulus]) :
    Jobs ℓ (plant N k e (period j) a g (10^j)) (tally N ℓ j e) := by
  induction k generalizing j e a g with
  | zero =>
    simp only [add_zero] at hs
    subst j
    rw [plant]
    apply Jobs.single
    exact (before_spec (k := 12) hN hl (by decide) (by decide) he ha hg).start hl
  | succ k ih =>
    rw [he.split hj]
    simp only [plant,show 7-(k+1)=j by omega]
    refine Jobs.append (L := [Task.pure (bump j blank)]) (Jobs.single
      ((bump_spec ℓ j).start hl)) ?_
    apply Jobs.branches
    intro d hd
    have ht := branch_iff hj (by omega) he ha hg hd
    by_cases hc : Node N (j+1) (e + period j*d)
    · simp only [if_pos (ht.mp hc),mul_comm 5 (period j),← P_next hj,← pow_succ]
      exact ih (by omega) (by omega) hc (mul_step ha hg d) (pow_step hj hg)
    simp only [if_neg (mt ht.mpr hc),tally_invalid (Nat.succ_pos _) hc]
    exact Jobs.nil _

theorem jobs_spec (hN : N ≤ 10^21) (hl : ℓ ≤ 80) (he : Node N 1 e) :
    Jobs ℓ (jobs N e) (tally N ℓ 1 e) := by
  exact plant_spec (j := 1) (k := 6) hN hl (by decide) (by decide) he
    (power_congr 2 187 (e + period 80) (by have := he.cap; norm_num [period]; omega))
    (Nat.ModEq.refl 16)

noncomputable def count (N ℓ : ℕ) := if ℓ = 0 then 1 else (nodes N ℓ).card

theorem histogram_spec (h₀ : 2 ≤ N) (hN : N ≤ 10^21) (hl : ℓ ≤ 80) :
    (histogram N)[ℓ]? = some (count N ℓ) := by
  obtain ⟨h₁,h₂⟩ := first_nodes h₀
  have hh := ((jobs_spec hN hl h₁).append (jobs_spec hN hl h₂)).start hl
  have hb := bump_spec ℓ 0 _ _ hh
  rw [histogram,hb,count]
  by_cases h : ℓ = 0
  · subst ℓ
    simp [tally_early (by decide : 0 < 1)]
  rw [if_neg h,if_neg (Ne.symm h),add_zero,nodes_card _ (Nat.pos_of_ne_zero h)]

end EvenPowerDigits.Search.Table
