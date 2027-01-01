module

public import CountingV3.SampleOffset

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law
variable {A : Alphabet} {N K T : ℕ} [NeZero N] {ε : ℝ}

/-- The two strict margins absorb the added frequencies and permit a
new mesh after the frequency translation. -/
def Low (A : Alphabet) (T : ℕ) (ε : ℝ) :=
  Approx A A.m T ε ∧
  (∀ c : ZMod (2^A.m), A.massAt A.m c.val + ε ≤ 2.9809^A.m) ∧
  (∃ (B : ℝ) (M : ℕ), B+ε < 1.826952^A.m ∧
    Alphabet.Mesh A.m M (fun x => Slope.N 3 (A.psi A.m x)) (A.Lpsi A.m) B) ∧
  (∀ a : R5 A.m, good univ a → ∀ c : ZMod (2^A.m),
    ∃ (B : ℝ) (M : ℕ), B+ε*3^A.m < Alphabet.fiveRate^A.m ∧
      Alphabet.Mesh A.m M (fun x => A.V A.m c.val x a 0) (A.Lval A.m c.val) B)

theorem low_core (h : Low A T ε) {u : ZMod N → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu' : ∑ z, u z ≤ ε) (d : ℤ) : (offset (full A u hu) d).LowCore := by
  obtain ⟨_,hm,⟨B,M,hB,he⟩,hv⟩ := h
  let C := full A u hu
  let P := offset C d
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · intro c
    let r := (c.val:ℤ)-delta C d
    change P.massAt C.m c.val ≤ (2.9809:ℝ)^A.m
    rw [offset_mass C d]
    refine (mass_aug A u hu r).trans ((add_le_add le_rfl hu').trans ?_)
    rw [Alphabet.massAt,A.words_eq _ r]
    exact hm _
  · refine mesh_exists hB ?_ _
    intro x
    change Slope.N 3 (P.psi C.m x) ≤ _
    rw [offset_psi C d]
    exact (psi_norm A u hu x).trans (add_le_add (A.psi_mesh (by norm_num) he x) hu')
  intro a ha c
  let r := (c.val:ℤ)-delta C d
  obtain ⟨D,I,hD,hh⟩ := hv a ha (r:ZMod (2^A.m))
  refine mesh_exists hD ?_ _
  intro x
  change P.V C.m c.val x a 0 ≤ _
  refine (offset_V C d c.val x a).le.trans ?_
  refine (V_aug A u hu r _ a).trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hu' (by positivity)))
  refine (V_residue A r _ a).le.trans ?_
  exact A.V_mesh hh _

theorem low_data (h : Low A T ε) (hk : 0 < K) (hn : N = K*T^2) :
    ∃ B : Alphabet, B.m = A.m ∧ (ofAlphabet B B.m).Model B.m N ∧
      ∀ c, (offset B c).LowCore := by
  obtain ⟨u,hu,hu',hv⟩ := generated A h.1 hk hn
  exact ⟨full A u hu,rfl,hv,low_core h hu hu'⟩

end
end CountingV3.Projected.Sample
