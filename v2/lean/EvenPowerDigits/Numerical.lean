import EvenPowerDigits.WeightTable

/-! The 2^20 lifted residues for the common upper and lower bounds.
Each independent leaf proof checks 16,384 rows. Splitting the proof lets
Lean schedule these jobs in parallel and release their temporary memory.
-/

namespace EvenPowerDigits.Certificate

noncomputable def weights : Nat → Nat := wordWeights 19

noncomputable def valid := test weights 524288 314573 2499988 2500012 1000000

private theorem pair {k i : Nat}
    (l : allRows valid k (i*2) = true) (r : allRows valid k (i*2+1) = true) :
    allRows valid (k+1) i = true := by rw [allRows, l, r]; rfl

section
set_option maxHeartbeats 0
private theorem part0 : allRows valid 14 0 = true := by decide +kernel
private theorem part1 : allRows valid 14 1 = true := by decide +kernel
private theorem part2 : allRows valid 14 2 = true := by decide +kernel
private theorem part3 : allRows valid 14 3 = true := by decide +kernel
private theorem part4 : allRows valid 14 4 = true := by decide +kernel
private theorem part5 : allRows valid 14 5 = true := by decide +kernel
private theorem part6 : allRows valid 14 6 = true := by decide +kernel
private theorem part7 : allRows valid 14 7 = true := by decide +kernel
private theorem part8 : allRows valid 14 8 = true := by decide +kernel
private theorem part9 : allRows valid 14 9 = true := by decide +kernel
private theorem part10 : allRows valid 14 10 = true := by decide +kernel
private theorem part11 : allRows valid 14 11 = true := by decide +kernel
private theorem part12 : allRows valid 14 12 = true := by decide +kernel
private theorem part13 : allRows valid 14 13 = true := by decide +kernel
private theorem part14 : allRows valid 14 14 = true := by decide +kernel
private theorem part15 : allRows valid 14 15 = true := by decide +kernel
private theorem part16 : allRows valid 14 16 = true := by decide +kernel
private theorem part17 : allRows valid 14 17 = true := by decide +kernel
private theorem part18 : allRows valid 14 18 = true := by decide +kernel
private theorem part19 : allRows valid 14 19 = true := by decide +kernel
private theorem part20 : allRows valid 14 20 = true := by decide +kernel
private theorem part21 : allRows valid 14 21 = true := by decide +kernel
private theorem part22 : allRows valid 14 22 = true := by decide +kernel
private theorem part23 : allRows valid 14 23 = true := by decide +kernel
private theorem part24 : allRows valid 14 24 = true := by decide +kernel
private theorem part25 : allRows valid 14 25 = true := by decide +kernel
private theorem part26 : allRows valid 14 26 = true := by decide +kernel
private theorem part27 : allRows valid 14 27 = true := by decide +kernel
private theorem part28 : allRows valid 14 28 = true := by decide +kernel
private theorem part29 : allRows valid 14 29 = true := by decide +kernel
private theorem part30 : allRows valid 14 30 = true := by decide +kernel
private theorem part31 : allRows valid 14 31 = true := by decide +kernel
private theorem part32 : allRows valid 14 32 = true := by decide +kernel
private theorem part33 : allRows valid 14 33 = true := by decide +kernel
private theorem part34 : allRows valid 14 34 = true := by decide +kernel
private theorem part35 : allRows valid 14 35 = true := by decide +kernel
private theorem part36 : allRows valid 14 36 = true := by decide +kernel
private theorem part37 : allRows valid 14 37 = true := by decide +kernel
private theorem part38 : allRows valid 14 38 = true := by decide +kernel
private theorem part39 : allRows valid 14 39 = true := by decide +kernel
private theorem part40 : allRows valid 14 40 = true := by decide +kernel
private theorem part41 : allRows valid 14 41 = true := by decide +kernel
private theorem part42 : allRows valid 14 42 = true := by decide +kernel
private theorem part43 : allRows valid 14 43 = true := by decide +kernel
private theorem part44 : allRows valid 14 44 = true := by decide +kernel
private theorem part45 : allRows valid 14 45 = true := by decide +kernel
private theorem part46 : allRows valid 14 46 = true := by decide +kernel
private theorem part47 : allRows valid 14 47 = true := by decide +kernel
private theorem part48 : allRows valid 14 48 = true := by decide +kernel
private theorem part49 : allRows valid 14 49 = true := by decide +kernel
private theorem part50 : allRows valid 14 50 = true := by decide +kernel
private theorem part51 : allRows valid 14 51 = true := by decide +kernel
private theorem part52 : allRows valid 14 52 = true := by decide +kernel
private theorem part53 : allRows valid 14 53 = true := by decide +kernel
private theorem part54 : allRows valid 14 54 = true := by decide +kernel
private theorem part55 : allRows valid 14 55 = true := by decide +kernel
private theorem part56 : allRows valid 14 56 = true := by decide +kernel
private theorem part57 : allRows valid 14 57 = true := by decide +kernel
private theorem part58 : allRows valid 14 58 = true := by decide +kernel
private theorem part59 : allRows valid 14 59 = true := by decide +kernel
private theorem part60 : allRows valid 14 60 = true := by decide +kernel
private theorem part61 : allRows valid 14 61 = true := by decide +kernel
private theorem part62 : allRows valid 14 62 = true := by decide +kernel
private theorem part63 : allRows valid 14 63 = true := by decide +kernel
end

theorem checked : allRows valid 20 0 = true := by
  have b0 : allRows valid 17 0 = true := (pair (pair (pair part0 part1) (pair part2 part3)) (pair (pair part4 part5) (pair part6 part7)))
  have b1 : allRows valid 17 1 = true := (pair (pair (pair part8 part9) (pair part10 part11)) (pair (pair part12 part13) (pair part14 part15)))
  have b2 : allRows valid 17 2 = true := (pair (pair (pair part16 part17) (pair part18 part19)) (pair (pair part20 part21) (pair part22 part23)))
  have b3 : allRows valid 17 3 = true := (pair (pair (pair part24 part25) (pair part26 part27)) (pair (pair part28 part29) (pair part30 part31)))
  have b4 : allRows valid 17 4 = true := (pair (pair (pair part32 part33) (pair part34 part35)) (pair (pair part36 part37) (pair part38 part39)))
  have b5 : allRows valid 17 5 = true := (pair (pair (pair part40 part41) (pair part42 part43)) (pair (pair part44 part45) (pair part46 part47)))
  have b6 : allRows valid 17 6 = true := (pair (pair (pair part48 part49) (pair part50 part51)) (pair (pair part52 part53) (pair part54 part55)))
  have b7 : allRows valid 17 7 = true := (pair (pair (pair part56 part57) (pair part58 part59)) (pair (pair part60 part61) (pair part62 part63)))
  exact (pair (pair (pair b0 b1) (pair b2 b3)) (pair (pair b4 b5) (pair b6 b7)))

end EvenPowerDigits.Certificate
