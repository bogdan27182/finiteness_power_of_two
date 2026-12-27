module

public import CountingV3.Approximation

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted Law
variable (A : Alphabet) {N : ℕ} [NeZero N] (u : ZMod N → ℝ) (hu : ∀ i, 0 ≤ u i)

def full : Alphabet where
  m := A.m
  hm := A.hm
  size := A.count A.m + N
  hs := Nat.add_pos_right _ (NeZero.pos _)
  val v := if v.val < A.count A.m then A.valAt A.m v else (↑(v.val-A.count A.m):ℤ)
  coef _ := 0
  mass v := if v.val < A.count A.m then A.W A.m v else u (↑(v.val-A.count A.m):ZMod N)
  dominates v := by
    rw [norm_zero]
    split
    · exact A.W_nn ..
    exact hu _

theorem old (v : ℕ) (hv : v < A.count A.m) :
    (full A u hu).valAt A.m v = A.valAt A.m v ∧
    (full A u hu).W A.m v = A.W A.m v := by
  have he : v < A.count A.m + N := by omega
  simp [full,Alphabet.valAt,Alphabet.W,Nat.div_self A.mp,Alphabet.muls,Alphabet.ix,
    Alphabet.digit,Nat.mod_eq_of_lt he,hv]

theorem fresh (v : ℕ) (hv : v < N) :
    (full A u hu).valAt A.m (A.count A.m+v) = v ∧
    (full A u hu).W A.m (A.count A.m+v) = u v := by
  have he : A.count A.m+v < A.count A.m + N := by omega
  simp [full,Alphabet.valAt,Alphabet.W,Nat.div_self A.mp,Alphabet.muls,Alphabet.ix,
    Alphabet.digit,Nat.mod_eq_of_lt he]

theorem count : (full A u hu).count A.m = A.count A.m + N := by
  change _ ^ (A.m/A.m) = _
  rw [Nat.div_self A.mp,pow_one]
  rfl

theorem sum_all {β : Type} [AddCommMonoid β] (f : ℕ → β) :
    ∑ v ∈ range ((full A u hu).count A.m), f v =
      (∑ v ∈ range (A.count A.m), f v) + ∑ z : ZMod N, f (A.count A.m+z.val) := by
  rw [count,sum_range_add]
  congr 1
  symm
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
  intro j hj
  exact ⟨j,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩

theorem sum_full {β : Type} [AddCommMonoid β] (f : ℤ → ℝ → β) :
    ∑ v ∈ range ((full A u hu).count A.m),
      f ((full A u hu).valAt A.m v) ((full A u hu).W A.m v) =
      (∑ v ∈ range (A.count A.m), f (A.valAt A.m v) (A.W A.m v)) +
        ∑ z : ZMod N, f z.val (u z) := by
  rw [sum_all]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [(old A u hu _ (mem_range.mp hv)).1,
      (old A u hu _ (mem_range.mp hv)).2]
  exact sum_congr rfl fun z _ => by rw [(fresh A u hu _ z.val_lt).1,(fresh A u hu _ z.val_lt).2,
    ZMod.natCast_zmod_val]

end
end CountingV3.Projected.Sample
