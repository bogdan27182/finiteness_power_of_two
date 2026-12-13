import EvenPowerDigits.Statements.Decimal
import EvenPowerDigits.Search.Sparse

namespace EvenPowerDigits.Statements

noncomputable section

open Finset
open scoped Pointwise Classical

/-- The quantitative estimate in Theorem 1.5, before imposing a cutoff
on the weight. No upper bound on the exponent is an input. -/
theorem sparse_exact {r u H : ℕ} (hr : r = 1 ∨ r = 2)
    (hw : ((5:ℕ).digits u).countP (· != 0) ≤ H)
    (hd : ∀ d ∈ (10:ℕ).digits (2^(r+4*u)), d < 5) : r + 4*u ≤ Search.cap 2 H := by
  apply sparse_bound H _ ((admissible_digits _).mpr hd)
  rw [show (r + 4*u)/4 = u by omega]
  exact hw

theorem sparse_positive {n H : ℕ} (hn : 1 ≤ n) (hw : weightFive ((n-1)/4) ≤ H)
    (hd : ∀ d ∈ (10:ℕ).digits (2^n), Even d) : n ≤ Search.cap 2 H + 1 := by
  rw [← odd_zero,← Nat.sub_add_cancel hn,pow_succ',doubling,large_zero] at hd
  have he := sparse_bound H _ ((admissible_digits _).mpr hd) hw
  omega

theorem sparse_finite (H : ℕ) :
    {n : ℕ | 1 ≤ n ∧ weightFive ((n-1)/4) ≤ H ∧
      ∀ d ∈ (10:ℕ).digits (2^n), Even d}.Finite := by
  refine (Set.finite_Iic (Search.cap 2 H + 1)).subset ?_
  rintro n ⟨hn,hw,hd⟩
  exact sparse_positive hn hw hd

theorem first_five :
    ([1,2,3,6,11] : List ℕ).map (fun n => (2:ℕ)^n) = [2,4,8,64,2048] ∧
    ∀ n ∈ ([1,2,3,6,11] : List ℕ), oddCount (2^n) = 0 := by
  refine ⟨by decide,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl|rfl|rfl|rfl) <;> decide +kernel

end
end EvenPowerDigits.Statements
