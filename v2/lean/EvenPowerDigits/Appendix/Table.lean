import EvenPowerDigits.Appendix.Rows
import EvenPowerDigits.Norm.Operators

namespace EvenPowerDigits.Appendix

open Parameters Moment

namespace Parameters

open Norms Finset

/-- Apply the operator of equation (9) to the nth simultaneous iterate. -/
noncomputable def action (q : Parameters) (n i a : ℕ) :=
  match q.p with
  | .fourth => R₄ q.d q.m (U q.m) (q.entry n) i a
  | .peak => Rmax q.d q.m (U q.m) (q.entry n) i a

private theorem peak_eq (q : Parameters) (n i a : ℕ) :
    Mode.peak.aggregate (branch q.d q.m (U q.m) (q.entry n) i a) =
      Rmax q.d q.m (U q.m) (q.entry n) i a := by
  rw [Rmax]
  apply le_antisymm
  · exact peak_le.mpr fun _ hb => le_sup' _ (mem_range.mpr hb)
  exact sup'_le _ _ fun _ hb => peak_le.mp le_rfl _ (mem_range.mp hb)

/-- Exact rounded update expressed with the two operators of Section 3. -/
theorem floor_action (q : Parameters) (n i a : ℕ) (hi : i < q.m) (ha : a < q.N) :
    q.value (n+1) i a = ⌊q.action n i a⌋₊ := by
  rw [q.update n hi ha,action,image]
  cases h : q.p with
  | fourth => simp [Mode.exponent,Mode.aggregate,R₄]
  | peak => simp only [Mode.exponent, Nat.cast_one, inv_one, Real.rpow_one, peak_eq]

noncomputable def operatorRatio (q : Parameters) (i a : ℕ) :=
  (q.action q.updates i a / q.entry q.updates i a)^q.p.exponent

theorem ratio_eq (q : Parameters) (i a : ℕ) : q.ratio i a = q.operatorRatio i a := by
  rw [ratio,operatorRatio,div_pow,action,image]
  cases h : q.p with
  | fourth => simp only [Mode.exponent,R₄_pow,Mode.aggregate]
  | peak => simp only [Mode.exponent,pow_one,peak_eq]

end Parameters

/-- A row of Table 3. Here d is the positive depth shown in the paper.
The designated pair is in range, attains the largest ratio, and satisfies
the strict inequality printed in the column headed Bound. -/
def Row (q : Parameters) (p : Mode) (d M size seed updates : ℕ) (rate : ℝ) (i a : ℕ) : Prop :=
  q.p = p ∧ q.d+1 = d ∧ q.m = M ∧ q.size = size ∧ q.seed = seed ∧ q.updates = updates ∧
  i < q.m ∧ a < q.N ∧
  (∀ i < q.m, ∀ a < q.N, 0 < q.value updates i a) ∧
  IsGreatest {r : ℝ | ∃ j < q.m, ∃ b < q.N, r = q.operatorRatio j b} (q.operatorRatio i a) ∧
  q.operatorRatio i a < rate

theorem Parameters.Valid.row {q : Parameters} (h : q.Valid) :
    Row q q.p (q.d+1) q.m q.size q.seed q.updates (q.rate/1000) q.i q.a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,h.ri,h.ra,by simpa only [ratio_eq] using certificate h⟩

end EvenPowerDigits.Appendix
