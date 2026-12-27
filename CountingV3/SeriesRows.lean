module

public import CountingV3.SeriesModels

@[expose] public section

namespace CountingV3.Projected
noncomputable section
open Real Finset Filter EvenPowerDigits Completion Slope
open scoped Classical ComplexConjugate
open Weighted Sample Law Shape
set_option maxHeartbeats 1500000

open Correlations
open scoped Topology

/-- The extra unit of slack absorbs all the Fourier tails at once. -/
theorem spare {r : ℕ} (F : Series) (U : ℝ)
    (h : ∀ c, cube (corr (F.total r c)) ≤ U * 33.896^r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ZMod (10^r),
      cube (corr (fun z => F.total r c.val z + ε)) ≤ (U+1) * 33.896^r := by
  apply Eventually.exists_gt
  rw [eventually_all]
  intro c
  let f (t : ℝ) := cube (corr fun z => F.total r c.val z + t)
  have hc : Continuous f := by unfold f cube corr; fun_prop
  have hh : f 0 < (U+1)*33.896^r := by
    simp only [f,add_zero]
    exact (h _).trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  exact (hc.continuousAt.eventually (gt_mem_nhds hh)).mono (fun _ ht => ht.le)

theorem row_models (h : CorrelationEstimate) :
    ∃ r : ℕ, 0 < r ∧ ∀ N : ℕ, [NeZero N] → ∃ Q : Law, Q.Model r N ∧ Q.Pass r := by
  obtain ⟨U,hU,h⟩ := h
  obtain ⟨r,hr,hr',hb⟩ := long_block (U+1) (by positivity)
  obtain ⟨hd,hp,F,hf,hc⟩ := h r hr hr'
  obtain ⟨ε,he,hε⟩ := spare F U hc
  refine ⟨r,hr,fun N _ => ?_⟩
  have hn := npos (N := N)
  obtain ⟨k,hk,ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (F.tail_small (div_pos he hn))).exists
  obtain ⟨u,hu,hu',hv⟩ := F.finite_model (by decide : 8 ≤ 8) hk hf ht.le
  let A := F.trunc (by decide : 8 ≤ 8) hk
  refine ⟨_,hv,fun c => ?_⟩
  rw [reduce_total _ r c]
  let d := (c:ZMod (10^r))
  let M := fun z => F.total r d.val z + ε
  refine test_mono (g := M) (Law.total_nn _ _ _) (fun z => (total_full A u hu ..).trans
    (add_le_add (F.trunc_total (by decide : 8 ≤ 8) hk ..) hu')) ?_
  intro b x y
  have hp' (t : ℝ) : cube (energy (phi r t)) ≤ 5^(4*r)*(U+1)*428.878^r := by
    refine (hp t).trans ?_; gcongr; linarith
  refine ⟨phi r x,phi r y,fun _ => le_rfl,fun _ => le_rfl,
    hb _ M _ _ (fun _ => Nat.cast_nonneg _) (fun z => add_nonneg (F.total_nn ..) he.le)
      ((hd b).trans ?_) (hε d) (hp' x) (hp' y)⟩
  gcongr; linarith

theorem series_tables (digit : ∃ F : Series, F.Digit)
    (five : ∃ m : ℕ, 8 ≤ m ∧ ∃ F : Series, F.Five m)
    (corrs : CorrelationEstimate) :
    ∃ (M : ℕ) (D : ℝ), 0 < M ∧ 1 ≤ D ∧ Tables M D := by
  obtain ⟨P,hP⟩ := digit
  obtain ⟨m,hm,F,hF⟩ := five
  obtain ⟨r,hr,h⟩ := row_models corrs
  have he : 1 ≤ P.budget := le_max_left ..
  have hex (j : ℕ) : ∃ N : ℕ, 0 < N ∧ 10^j ∣ N ∧ Law.Data m r N P.budget := by
    let N := 10^j
    have hn : 0 < N := by unfold N; positivity
    have : NeZero N := ⟨hn.ne'⟩
    exact ⟨N,hn,dvd_rfl,Series.one_model hP N,Series.five_model hm hF N,h N⟩
  obtain ⟨D,hd,hD⟩ := tables hr he hex
  exact ⟨m,D,by omega,hd,hD⟩

end
end CountingV3.Projected
