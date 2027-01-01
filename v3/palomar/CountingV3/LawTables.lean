module

public import CountingV3.LawOffset

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape Weighted
variable {M N R k j w s : ℕ} {D E : ℝ} {P : Law}

def Data (M R N : ℕ) (E : ℝ) :=
  (∃ P : Law, P.Model 1 N ∧ (∀ c z, P.total 1 c z ≤ 1.81) ∧ P.norm ≤ E) ∧
  (∃ A : Alphabet, A.m = M ∧ (ofAlphabet A A.m).Model A.m N ∧
    ∀ c, (offset A c).LowCore) ∧ (∃ Q : Law, Q.Model R N ∧ Q.Pass R)

theorem low (hd : (5*E)^M ≤ D) (he : 1 ≤ E) (hw : w ≤ j)
    (h : Data M R N E) :
    ∃ B : Law, B.Model (w+s) N ∧ ∀ U : R5 (w+s) → ℝ,
      (∀ d, U d ≤ B.total (w+s) 0 (2^j*d)) → Cover M s j w U D := by
  obtain ⟨⟨P,hP,hp,hp'⟩,⟨A,rfl,hA,ha⟩,_⟩ := h
  obtain ⟨t,m,hs,hm,ht⟩ : ∃ t m, s = t+m ∧ m < A.m ∧ A.m ∣ t :=
    ⟨A.m*(s/A.m),s%A.m,by have := Nat.mod_add_div s A.m; omega,
      Nat.mod_lt _ A.mp,dvd_mul_right ..⟩
  subst s
  obtain ⟨Q,hQ,hq,_⟩ := one_power hP hp hp' m
  obtain ⟨W,hW,_,hw'⟩ := one_power hP hp hp' w
  have hh : 5^m*Q.norm ≤ D := by
    refine le_trans (mul_le_mul_of_nonneg_left hq (by positivity)) ?_
    rw [← mul_pow]
    exact (pow_le_pow_right₀ (by linarith) hm.le).trans hd
  refine ⟨_,model_mul hW (model_mul (model_block hA ht) hQ),fun U hu => ?_⟩
  exact cover hw hm ht (hw' 0 0) hh (offset_shift A ha ht) (fun d _ => hu d)

theorem common (hk : 0 < k) (hj : k ≤ j) (hd : (5*E)^M ≤ D) (he : 1 ≤ E)
    (h : Data M R N E) :
    ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧ (∀ w < k, ∀ s, s+w = k → Cover M s j w U D) ∧
      ∀ d, ∃ P : Law, P.Model k N ∧ P.total k 0 (2^j*d) ≤ U d := by
  have hl (w : Fin k) : ∃ B : Law, B.Model k N ∧ ∀ U : R5 k → ℝ,
      (∀ d, U d ≤ B.total k 0 (2^j*d)) → Cover M (k-w.val) j w.val U D := by
    have hh := low (s := k-w.val) hd he (w.isLt.le.trans hj) h
    rwa [Nat.add_sub_of_le w.isLt.le] at hh
  choose B hB hb using hl
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let f (d : R5 k) (w : Fin k) := (B w).total k 0 (2^j*d)
  choose x hx hh using fun d => exists_min_image univ (f d) univ_nonempty
  refine ⟨fun d => f d (x d),fun d => total_nn ..,fun w hw s hs => ?_,
    fun d => ⟨_,hB (x d),le_rfl⟩⟩
  rw [show s = k-w by omega]
  exact hb ⟨w,hw⟩ _ fun d => hh d _ (mem_univ _)

theorem tables (hr : 0 < R) (he : 1 ≤ E)
    (h : ∀ j : ℕ, ∃ N : ℕ, 0 < N ∧ 10^j ∣ N ∧ Data M R N E) :
    ∃ D : ℝ, 1 ≤ D ∧ Tables M D := by
  let B := E^(2*R)
  have hb : 1 ≤ B := one_le_pow₀ he
  let D := max ((5*E)^M) (overhead R B)
  have hd : (5*E)^M ≤ D := le_max_left ..
  refine ⟨D,(one_le_pow₀ (by linarith)).trans hd,fun k h' hk => ?_⟩
  obtain ⟨N,hN,hn,hh⟩ := h (k+h')
  obtain ⟨U,hu,hc,hp⟩ := common hk (Nat.le_add_right k h') hd he hh
  refine ⟨U,hu,hc,?_,?_⟩
  · rintro rfl d
    obtain ⟨P,hP,ht⟩ := hp d
    exact (alias_le hP hn d hN).trans ht
  intro hl
  obtain ⟨⟨P,hP,ht,hp'⟩,_,⟨Q,hQ,hq⟩⟩ := hh
  have hs (i : ℕ) (hi : i ≤ 2*R) : ∃ V : Law, V.Model i N ∧ ∀ c z, V.total i c z ≤ B := by
    obtain ⟨V,hV,hv,_⟩ := one_power hP ht hp' i
    exact ⟨V,hV,fun c z => (V.total_le c z).trans (hv.trans (pow_le_pow_right₀ he hi))⟩
  obtain ⟨V,hV,hv⟩ := high hr hQ hq hs h'
  exact upper hn hN hb hl hV hv hp (le_max_right ..)

end
end CountingV3.Projected.Law
