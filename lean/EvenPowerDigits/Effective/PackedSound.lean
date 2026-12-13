import EvenPowerDigits.Effective.Packed
import EvenPowerDigits.Explicit.Certificates
import EvenPowerDigits.WeightProof

namespace EvenPowerDigits.Effective

noncomputable section

open Certificate Explicit
open scoped Pointwise Classical

theorem update_correct {t : ℕ}
    (h : ∀ i < 2^t, entry (counts t) i = packed t i) (u : ℕ) :
    Explicit.row (counts t) (2^t) (inverse (2^t)) u =
      update (packed t) (2^t) (inverse (2^t)) u := by
  unfold Explicit.row update
  simp only [h _ (Nat.mod_lt _ (by positivity : 0 < 2^t))]

theorem packed_correct {t : ℕ}
    (h : ∀ j < t, allRows (step j) (j+1) 0 = true) :
    ∀ i < 2^t, entry (counts t) i = packed t i := by
  induction t with
  | zero =>
    intro i hi
    have := show i = 0 by rw [pow_zero] at hi;omega
    subst i
    decide +kernel
  | succ t ih =>
    intro i hi
    have hb := allRows_spec (h t (by omega)) i (by simp) (by simpa using hi)
    rw [step,verify,Nat.beq_eq] at hb
    rw [hb,← update_correct (ih (fun j hj => h j (by omega)))]
    have hi' : i < 2*2^t := by rwa [← pow_succ']
    simp [counts,entry,hi']

theorem diff_eq (h : ∀ i < 2^19, entry (counts 19) i = weights i) (u : ℕ) :
    discrepancy (counts 19) 524288 314573 u = diff weights u := by
  have he : Explicit.row (counts 19) 524288 314573 u = update weights 524288 314573 u :=
    update_correct (t := 19) h u
  unfold discrepancy diff
  rw [he,h (u%524288) (Nat.mod_lt _ (by decide : 0 < 524288))]

theorem final_spec (h : allRows last 20 0 = true) {u : ℕ} (hu : u < 2^20) :
    27494684 ≤ weights (u%524288) ∧ weights (u%524288) ≤ 47150286 ∧
    29883391 * diff weights u ≤ 677 * weights (u%524288) := by
  have hh := allRows_spec h u (by simp) hu
  simpa only [last,Bool.and_eq_true,Nat.ble_eq,and_assoc] using hh

theorem imbalance_iff (t p q : ℕ) :
    imbalanceCheck t p q = true ↔
      (∀ u < 2 * 2^t, 0 < entry (counts t) (u % 2^t) ∧
        q * discrepancy (counts t) (2^t) (inverse (2^t)) u ≤ p * entry (counts t) (u % 2^t)) ∧
      (∃ u < 2 * 2^t, q * discrepancy (counts t) (2^t) (inverse (2^t)) u =
        p * entry (counts t) (u % 2^t)) := by
  simp only [imbalanceCheck,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    sweep_iff,bne_iff_ne,decide_eq_true_eq,Nat.ble_eq]
  push Not
  rfl

theorem checked_imbalance (h : ∀ i < 2^19, entry (counts 19) i = weights i)
    (hh : allRows last 20 0 = true) : imbalanceCheck 19 677 29883391 = true := by
  have hw (u : ℕ) : entry (counts 19) (u % 2^19) = weights (u % 524288) :=
    h _ (Nat.mod_lt _ (by decide))
  have hd (u : ℕ) :
      discrepancy (counts 19) (2^19) (inverse (2^19)) u = diff weights u := diff_eq h u
  apply (imbalance_iff 19 677 29883391).mpr
  constructor
  · intro u hu
    obtain ⟨hl,_,he⟩ := final_spec hh (u := u) hu
    rw [hw,hd]
    exact ⟨lt_of_lt_of_le (by decide : 0 < 27494684) hl,he⟩
  refine ⟨172947,by decide,?_⟩
  rw [hw,hd]
  exact imbalance_hit

end
end EvenPowerDigits.Effective
