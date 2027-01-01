module

public import CountingV3.SampleModel

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law Shape
variable {N T i K : ℕ} [NeZero N] {ε : ℝ} {A : Alphabet}

theorem reduce_total (P : Law) (i : ℕ) (c : ℤ) :
    P.total i c = P.total i (c:ZMod (10^i)).val := by
  let z := (c:ZMod (10^i)).val
  have hd : (10:ℤ)^i ∣ (z:ℤ)-c := by
    have hh := (ZMod.intCast_eq_intCast_iff c (z:ℤ) (10^i)).mp
      (by rw [Int.cast_natCast,show z = _ from rfl,ZMod.natCast_zmod_val])
    simpa using hh.dvd
  funext q
  have he (v : ℤ) : target i (v-c) q ↔ target i (v-z) q := by
    rw [target_rep,target_rep,show v-c-rep q = v-z-rep q + (z-c) by ring,dvd_add_left hd]
  unfold Law.total Law.selected
  simp only [he,z]

open Correlations in
theorem test_mono {f g : R5 i → ℝ} (hf : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a)
    (ht : Test g) : Test f := by
  intro c x y
  obtain ⟨P,Q,hp,hq,hb⟩ := ht c x y
  have hh : cube (corr f) ≤ cube (corr g) := by
    refine sum_le_sum fun d _ => pow_le_pow_left₀ (corr_nonneg hf d) ?_ _
    exact sum_le_sum fun a _ => mul_le_mul (h a) (h _) (hf _) ((hf _).trans (h _))
  have he (t : R5 i → ℝ) : 0 ≤ cube (Correlations.energy t) :=
    cube_nonneg (corr_nonneg fun _ => sq_nonneg _)
  refine ⟨P,Q,hp,hq,le_trans ?_ hb⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cube_nonneg (corr_nonneg hf)) hh 2) (sq_nonneg _)) (he P)) (he Q)

def Digit (A : Alphabet) (T : ℕ) (ε : ℝ) :=
  Approx A 1 T ε ∧ ∀ c : ZMod 10, ∀ z, (ofAlphabet A A.m).total 1 c.val z + ε ≤ 1.81

def Rows (A : Alphabet) (i T : ℕ) (ε : ℝ) :=
  Approx A i T ε ∧ ∀ c : ZMod (10^i),
    GridTest (fun z => (ofAlphabet A A.m).total i c.val z + ε)

theorem digit (ht : Digit A T ε) (hk : 0 < K) (hn : N = K*T^2) :
    ∃ P : Law, P.Model 1 N ∧ (∀ c z, P.total 1 c z ≤ 1.81) ∧
      P.norm ≤ max 1 ((ofAlphabet A A.m).norm + ε) := by
  obtain ⟨u,hu,hu',hv⟩ := generated A ht.1 hk hn
  refine ⟨_,hv,fun c z => ?_,?_⟩
  · rw [reduce_total _ 1 c]
    exact (total_full A u hu ..).trans ((add_le_add le_rfl hu').trans (ht.2 _ z))
  rw [norm_full]
  exact (add_le_add le_rfl hu').trans (le_max_right ..)

theorem rows (ht : Rows A i T ε) (hk : 0 < K) (hn : N = K*T^2) :
    ∃ P : Law, P.Model i N ∧ P.Pass i := by
  obtain ⟨u,hu,hu',hv⟩ := generated A ht.1 hk hn
  refine ⟨_,hv,fun c => ?_⟩
  rw [reduce_total _ i c]
  exact test_mono (Law.total_nn _ _ _)
    (fun z => (total_full A u hu ..).trans (add_le_add le_rfl hu')) (of_grid (ht.2 _))

end
end CountingV3.Projected.Sample
