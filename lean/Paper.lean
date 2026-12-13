import EvenPowerDigits.Appendix.LogChecks
import EvenPowerDigits.Appendix.Powers
import EvenPowerDigits.Appendix.Table
import EvenPowerDigits.Dimension.Combinatorics
import EvenPowerDigits.Dimension.Limits
import EvenPowerDigits.Dimension.MeasureDimension
import EvenPowerDigits.Dimension.MeasureEstimates
import EvenPowerDigits.Dimension.NodaWeights
import EvenPowerDigits.Explicit.Bounds
import EvenPowerDigits.Explicit.GrowthCost
import EvenPowerDigits.Explicit.ImbalanceRates
import EvenPowerDigits.Higher.Statements
import EvenPowerDigits.Questions.Average
import EvenPowerDigits.Questions.Density
import EvenPowerDigits.Questions.Examples
import EvenPowerDigits.Questions.Language
import EvenPowerDigits.Questions.Targets
import EvenPowerDigits.Search.States
import EvenPowerDigits.Search.Terminal.Examples
import EvenPowerDigits.Search.Traversal
import EvenPowerDigits.Spectrum.Mass
import EvenPowerDigits.Statements.Analytic
import EvenPowerDigits.Statements.Blocks
import EvenPowerDigits.Statements.Finiteness
import EvenPowerDigits.Statements.OneBlock
import EvenPowerDigits.Statements.Runs
import EvenPowerDigits.Tables.AllLevels
import EvenPowerDigits.Tables.Before
import EvenPowerDigits.Tables.Consequences
import EvenPowerDigits.Tables.Initial
import EvenPowerDigits.TwoAdic.Iterations

/-!
# Counting powers of two with few odd decimal digits, draft v8

Theorems 1.1–1.4 and the bound and finiteness in Theorem 1.5.
For the finite classifications the inputs are explicit hypotheses.
No evaluation of the weight-12 or bounded-exponent searches is imported.
-/

namespace EvenPowerDigits.Paper

open Finset Statements
open scoped Classical

/-- Theorem 1.1. The implicit constant depends on K and is uniform in X. -/
theorem counting (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.55635:ℝ) :=
  counting_of_bound Statements.full.2.2 K

/-- Theorem 1.2. See Statements.Blocks for the definitions in terms of J. -/
theorem two_blocks :
    α < 0.55635 ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ τ : ℤ,
      1/4294967296 * (N J:ℝ)^(0.56932:ℝ) ≤ (suffix J τ).card ∧
      ((both J τ).card:ℝ) ≤ D * (N J:ℝ)^α ∧
      ∀ a : ℕ, (restrict J a (suffix J τ)).Nonempty →
        ((restrict J a (both J τ)).card:ℝ) / (restrict J a (suffix J τ)).card ≤
          C * (1 / (2.007:ℝ)^h J) ∧
        C * (1 / (2.007:ℝ)^h J) ≤ C * 2.007 * (N J:ℝ)^(-0.01298:ℝ) :=
  ⟨Statements.full.2.1,two_blocks_exact_of Statements.full.1⟩

/-- Theorem 1.3. All integer residues and all positive real losses. -/
theorem one_block (K : ℕ) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : ℤ,
      (((range (10^j)).filter fun W : ℕ =>
        (W:ℤ) ≡ u [ZMOD 2^j] ∧
          ((10:ℕ).digits W).countP (fun d => decide (5 ≤ d)) ≤ K).card : ℝ) ≤
          C * ((5/2:ℝ) * (5:ℝ)^δ)^j) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      S K X ≤ C * X^(1-Real.logb 5 2+ε)) :=
  ⟨fun _ hδ => words_exact K hδ,fun _ hε => one_block_exact K hε⟩

/-- Theorem 1.4. Both counts include m = 0 and permit real N. -/
theorem explicit_bounds {N : ℝ} (hn : 5 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => ∀ d ∈ (10:ℕ).digits (2^m), d < 5).card : ℝ) ≤
      11 * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 ∧
    ∀ K : ℕ, (((range (⌊N⌋₊+1)).filter fun m =>
      ((10:ℕ).digits (2^m)).countP (fun d => decide (5 ≤ d)) ≤ K).card : ℝ) ≤
      84 * (Real.logb 5 N + 2)^K * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 :=
  explicit_exact hn

/-- Theorem 1.5. The bound iterates e ↦ e+16·5^(e−1) starting from 2. -/
theorem sparse_finiteness (H : ℕ) :
    (∀ r u : ℕ, (r = 1 ∨ r = 2) → ((5:ℕ).digits u).countP (· != 0) ≤ H →
      (∀ d ∈ (10:ℕ).digits (2^(r+4*u)), d < 5) → r+4*u ≤ Search.cap 2 H) ∧
    {n : ℕ | 1 ≤ n ∧ ((5:ℕ).digits ((n-1)/4)).countP (· != 0) ≤ H ∧
      ∀ d ∈ (10:ℕ).digits (2^n), Even d}.Finite :=
  ⟨fun _ _ => sparse_exact, sparse_finite H⟩

/-- The remaining assertion of Theorem 1.5 given the finite weight test. -/
theorem through_twelve_of_check (hc : Search.through 12 = true)
    (r u : ℕ) (hr : r = 1 ∨ r = 2)
    (hw : ((5:ℕ).digits u).countP (· != 0) ≤ 12) :
    (∀ d ∈ (10:ℕ).digits (2^(r+4*u)), d < 5) ↔
      r+4*u = 1 ∨ r+4*u = 2 ∨ r+4*u = 5 ∨ r+4*u = 10 := by
  have he : weightFive ((r+4*u)/4) ≤ 12 := by
    rw [show (r + 4*u)/4 = u by omega]
    exact hw
  rw [← admissible_digits,Search.sparse_of_check hc _ he]
  omega

open Search

/-- A successful exponent must have a representative at every reached depth. -/
theorem shifted_of_empty {N k : ℕ} (hk : 0 < k) (h0 : k ≤ 320)
    (hempty : nodes N k = ∅) (m : ℕ) (hm : m ≤ N) :
    admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  by_cases h : m < 320
  · exact direct320 m h
  refine ⟨?_,by omega⟩
  intro hd
  obtain ⟨e, ⟨he,_⟩,_⟩ := follow hk le_rfl (show k ≤ m by omega) hm (fun i _ => hd i)
  have he' := mem_nodes.mpr he
  rw [hempty] at he'
  exact (notMem_empty e he').elim

/-- Theorem 1.6. Both assertions use just the empty last level of the tree. -/
theorem bounded_of_empty (h : nodes (10^21) 80 = ∅) :
    (∀ m : ℕ, 10 < m → m ≤ 10^21 → ∃ d ∈ (10:ℕ).digits (2^m), 5 ≤ d) ∧
    (∀ n : ℕ, 11 < n → n ≤ 10^21+1 → ∃ d ∈ (10:ℕ).digits (2^n), Odd d) := by
  constructor
  · intro m hm hx
    by_contra! hpass
    have := (shifted_of_empty (by decide) (by decide) h m hx).mp ((admissible_digits _).mpr hpass)
    omega
  intro n hn hx
  by_contra! hpass
  simp only [Nat.not_odd_iff_even] at hpass
  have he := Search.even_list (shifted_of_empty (by decide) (by decide) h (n-1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  have := he.mp ((every_even _).mp hpass)
  omega

/-- Connect the base-five implementation to the mathematical input for Theorem 1.6. -/
theorem empty_of_run {N k : ℕ} (hk : 0 < k) (h' : k ≤ 80)
    (h : Recipes.fivePower.level Recipes.allExponents N k = ∅) : nodes N k = ∅ :=
  (Recipes.fivePower_ok.level_eq N hk h').symm.trans h

/-- A zero in the count column is precisely emptiness at any positive depth. -/
theorem empty_of_zero_count {N k : ℕ} (hk : 0 < k)
    (h : Table.count N k = 0) : nodes N k = ∅ := by
  rw [Table.count, if_neg hk.ne', card_eq_zero] at h
  exact h

/-- The list of all five exponents in the abstract. -/
theorem list_of_empty (h : nodes (10^21) 80 = ∅) (n : ℕ)
    (hn : 1 ≤ n) (hx : n ≤ 10^21+1) :
    (∀ d ∈ (10:ℕ).digits (2^n), Even d) ↔ n ∈ ({1,2,3,6,11} : Finset ℕ) := by
  have he := Search.even_list (shifted_of_empty (by decide) (by decide) h (n-1) (by omega))
  rw [Nat.sub_add_cancel hn] at he
  simp only [every_even,he,mem_insert,mem_singleton]

/-- The two restrictions on any further solution, with both finite inputs visible. -/
theorem further_of_checks (hc : Search.through 12 = true) (h : nodes (10^21) 80 = ∅)
    {n : ℕ} (hn : 11 < n) (hd : ∀ d ∈ (10:ℕ).digits (2^n), Even d) :
    10^21+1 < n ∧ 13 ≤ ((5:ℕ).digits ((n-1)/4)).countP (· != 0) := by
  constructor
  · by_contra! hx
    have := (list_of_empty h n (by omega) hx).mp hd
    simp only [mem_insert,mem_singleton] at this
    omega
  change 13 ≤ weightFive ((n-1)/4)
  by_contra! hh
  have he := Search.even_list (Search.sparse_of_check hc (n-1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  have := he.mp ((every_even _).mp hd)
  omega

end EvenPowerDigits.Paper

namespace EvenPowerDigits.Appendix

open Parameters Moment

/-- Table 3 from the three finite comparisons for the printed iterates. -/
theorem transfer_table_of_checks (hs : small.test = true) (hl : large.test = true)
    (hu : uniform.test = true) :
    Row small .fourth 3 40 5000 (10^7) 16 1.54 2 123 ∧
    Row large .fourth 6 100 1562500 (10^7) 24 1.41 0 2841 ∧
    Row uniform .peak 7 10 781250 (10^12) 20 1.001 0 28409 := by
  have small_valid : small.Valid := ⟨by decide,by decide,by decide,by decide,hs⟩
  have large_valid : large.Valid := ⟨by decide,by decide,by decide,by decide,hl⟩
  have uniform_valid : uniform.Valid := ⟨by decide,by decide,by decide,by decide,hu⟩
  rw [show (1.54:ℝ) = small.rate/1000 by norm_num [small],
      show (1.41:ℝ) = large.rate/1000 by norm_num [large],
      show (1.001:ℝ) = uniform.rate/1000 by norm_num [uniform]]
  exact ⟨small_valid.row,large_valid.row,uniform_valid.row⟩

end EvenPowerDigits.Appendix
