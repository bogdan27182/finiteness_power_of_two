import CountingV3.BlockUniform

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

def rowBound (b : ℝ) :=
  if b = 4.431 then 5.316 else if b = 4.452 then 5.270 else
  if b = 4.479 then 5.215 else if b = 4.552 then 5.114 else (5.01223:ℝ)

theorem row_rate {b u v : ℝ} (h : listed b u v) :
    1 ≤ rowBound b ∧ 2 ≤ v ∧ Alphabet.Rate (rowBound b) v := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    refine ⟨by norm_num [rowBound],by norm_num,?_⟩
  · rw [show rowBound 4.431 = 5.316 by norm_num [rowBound]]
    exact contract1.2.1
  · rw [show rowBound 4.452 = 5.270 by norm_num [rowBound]]
    exact contract2.2.1
  · rw [show rowBound 4.479 = 5.215 by norm_num [rowBound]]
    exact contract3.2.1
  · rw [show rowBound 4.552 = 5.114 by norm_num [rowBound]]
    exact contract4.2.1
  · rw [show rowBound 4.6696 = 5.01223 by norm_num [rowBound]]
    exact contract5.2.1

def Data (G : PairGrid.Classes) := ∀ i, ∃ A : Alphabet,
  A.Positive ∧ A.Scalars (G.S i) (rowBound (G.b i))

theorem maximal_uniform (G : PairGrid.Classes) (data : LiftData) (d : Data G) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ∀ l : ℕ, ∀ M : ℝ, B ≤ M →
      PairGrid.MomentB (PairGrid.slopes (G.S i) l) (G.v i) M := by
  have he (i) : ∃ B : ℝ, 1 ≤ B ∧ ∀ l : ℕ, ∀ M : ℝ, B ≤ M →
      PairGrid.MomentB (PairGrid.slopes (G.S i) l) (G.v i) M := by
    obtain ⟨A,hp,hs⟩ := d i
    obtain ⟨ht,hv,hr⟩ := row_rate (G.params i)
    exact A.maximal hs ht hp data hv hr
  choose B hB h using he
  obtain ⟨a,_,ha⟩ := exists_max_image univ B univ_nonempty
  exact ⟨B a,hB a,fun i l M hm => h i l M ((ha i (mem_univ i)).trans hm)⟩

end
end CountingV3.Weighted
