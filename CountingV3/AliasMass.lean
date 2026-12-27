module

public import CountingV3.AliasLift

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Weighted
variable {s k w j t M : ℕ}

def keptWords (A : Alphabet) (t : ℕ) :=
  if t = 0 then {0} else A.set A.m t 0

def distribution (A : Alphabet) (t : ℕ) (z : R5 t) :=
  ∑ v ∈ (keptWords A t).filter (fun v => (A.valAt t v:R5 t) = z), A.W t v

def blockSum (A : Alphabet) (t : ℕ) (x : ℝ) (a : R5 t) :=
  if t = 0 then 1 else A.Y univ t x a

theorem block_nn (A : Alphabet) (t : ℕ) (x : ℝ) (a : R5 t) :
    0 ≤ blockSum A t x a := by
  unfold blockSum
  split
  · exact zero_le_one
  exact A.Y_nn ..

theorem block_eq (A : Alphabet) (t : ℕ) (x : ℝ) (a : R5 s)
    (ha : ¬5 ∣ a.val) :
    ∑ z : R5 t, distribution A t z * phi t x ((a.val:R5 t)*z) =
      blockSum A t x a.val := by
  have he : (∑ z : R5 t, distribution A t z * phi t x ((a.val:R5 t)*z)) =
      ∑ v ∈ keptWords A t, A.W t v * phi t x ((a.val:R5 t)*A.valAt t v) := by
    rw [← sum_fiberwise_of_maps_to
      (s := keptWords A t) (t := univ) (g := fun v => (A.valAt t v:R5 t)) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun z _ => ?_
    rw [distribution,sum_mul]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  rw [he,keptWords,blockSum]
  by_cases ht : t = 0
  · subst t
    simp [Alphabet.W,Alphabet.muls,Slope.phi,liftAbs,digitProduct,
      show EvenPowerDigits.words 0 = {0} by decide +kernel]
  have hg : Slope.good univ (a.val:R5 t) := by
    rw [Slope.good,ZMod.val_natCast,Nat.dvd_mod_iff (dvd_pow_self _ ht)]
    exact ⟨ha,mem_univ _⟩
  rw [if_neg ht,if_neg ht,Alphabet.Y,if_pos hg]
  rfl

def source (w t : ℕ) (U : R5 k → ℝ) (R : R5 k → R5 s) (z : R5 t) :=
  ∑ d ∈ (residues k w).filter (fun d => ((R d).val:R5 t) = z), U d

/-- Domination of the projected masses, residue by residue. The weights
and tables are independent of the slope and the real shift. -/
def Cover (M s j w : ℕ) (U : R5 k → ℝ) (D : ℝ) :=
  ∃ (R : R5 k → R5 s) (t : ℕ), t ≤ s ∧ s < t+M ∧ M ∣ t ∧
    (∀ d ∈ residues k w, (2:R5 k)^j*d = 10^w*(↑(R d).val:R5 k)) ∧
    ∃ (n : ℕ) (A : Fin n → Alphabet) (b : Fin n → ℝ),
      (∀ i, (A i).m = M ∧ (A i).LowCore ∧ 0 ≤ b i) ∧
      (∑ i, b i) ≤ D*1.81^w ∧
      ∀ z, source w t U R z ≤ ∑ i, b i * distribution (A i) t z

def charged (w : ℕ) (U : R5 k → ℝ) (R : R5 k → R5 s) (x : ℝ) (a : R5 s) :=
  if ¬5 ∣ a.val then ∑ d ∈ residues k w, U d * phi s x (a*R d) else 0

theorem charged_nn {U : R5 k → ℝ} (hu : ∀ d, 0 ≤ U d)
    (R : R5 k → R5 s) (w : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ charged w U R x a := by
  unfold charged
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (hu _) (pos ..)
  exact le_rfl

end
end CountingV3.Projected
