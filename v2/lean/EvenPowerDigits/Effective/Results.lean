import EvenPowerDigits.Effective.Endpoint
import EvenPowerDigits.Effective.Extrema

/-!
The Theorem 1.4 inequalities also follow from the short fourth-moment
certificate. This proof does not depend on native evaluation. The route
using the depth-thirty vector is in Explicit.Results.
-/

namespace EvenPowerDigits

open Finset
open scoped Classical

/-- An independent strengthening, by splitting at 50,000 powers of five.
The small and large windows each contribute at most 6 (5/2)^l before shifts. -/
theorem effective_endpoint {N : ℝ} (hn : 1 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => admissible (2^m)).card:ℝ) ≤
      10*N^(1-Real.logb 5 2)+1 ∧
    ∀ K, (((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card:ℝ) ≤
      80 * (Real.logb 5 N + 1)^K * N^(1-Real.logb 5 2)+1 :=
  Effective.endpoint_of_window Effective.word_upper hn

/-- Theorem 1.4 for real N, including the initial exponent m=0. -/
theorem explicit_bounds {N : ℝ} (hn : 5 ≤ N) :
    (((range (⌊N⌋₊+1)).filter fun m => admissible (2^m)).card : ℝ) ≤
      11 * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 ∧
    ∀ K : ℕ, (((range (⌊N⌋₊+1)).filter fun m => (largePositions (2^m)).ncard ≤ K).card : ℝ) ≤
      84 * (Real.logb 5 N + 2)^K * N^(0.56932344305:ℝ) + Real.logb 5 N + 2 :=
  Effective.explicit_of_window Effective.word_upper hn

end EvenPowerDigits
