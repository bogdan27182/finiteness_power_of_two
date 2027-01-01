module

public import CountingV3.SampleCore

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law

/-- Sufficient finite tests for Section 6. The polynomial arrays need
not agree at the three block lengths. -/
def Certificate :=
  ∃ (A B C : Alphabet) (R S T U : ℕ) (a b c : ℝ), 0 < R ∧
    Digit A S a ∧ Low B T b ∧ Rows C R U c

theorem finite_tables (h : Certificate) :
    ∃ (M : ℕ) (D : ℝ), 0 < M ∧ 1 ≤ D ∧ Tables M D := by
  obtain ⟨A,B,C,R,S,T,U,a,b,c,hr,hA,hB,hC⟩ := h
  have hs := hA.1.1
  have ht := hB.1.1
  have hu := hC.1.1
  let E := max 1 ((ofAlphabet A A.m).norm + a)
  have he : 1 ≤ E := le_max_left ..
  have hex (j : ℕ) : ∃ N : ℕ, 0 < N ∧ 10^j ∣ N ∧ Law.Data B.m R N E := by
    let N := 10^j*(S^2*T^2*U^2)
    have hn : 0 < N := by unfold N; positivity
    have : NeZero N := ⟨hn.ne'⟩
    refine ⟨N,hn,dvd_mul_right ..,?_,?_,?_⟩
    · exact digit hA (K := 10^j*T^2*U^2) (by positivity) (by unfold N; ring)
    · exact low_data hB (K := 10^j*S^2*U^2) (by positivity) (by unfold N; ring)
    · exact rows hC (K := 10^j*S^2*T^2) (by positivity) (by unfold N; ring)
  obtain ⟨D,hd,hD⟩ := tables hr he hex
  exact ⟨B.m,D,B.mp,hd,hD⟩

theorem profiles_from_samples (data : LiftData) (grid : SupGrowth) (h : Certificate) :
    ∃ D : ℝ, 1 ≤ D ∧ Profiles D := by
  obtain ⟨M,D,hm,hd,ht⟩ := finite_tables h
  exact profiles_of_expansion hm data grid hd (assembly hd (bands_of_tables hd ht))

end
end CountingV3.Projected.Sample
