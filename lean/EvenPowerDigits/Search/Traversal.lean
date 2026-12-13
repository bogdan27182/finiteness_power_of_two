import EvenPowerDigits.Search.Sparse

/-! No cutoff on the magnitude of the exponent in the weight traversal. -/

namespace EvenPowerDigits.Search

theorem sparse_sound {a g j k h e u : ℕ} (hj : 0 < j) (hs : j+k = 80)
    (he : 80 ≤ e) (ha : a ≡ 2^e [MOD modulus])
    (hg : g ≡ 2^Lift.period j [MOD modulus]) (hw : weightFive u ≤ h)
    (hp : passesLow 80 (2^(e + Lift.period j * u)))
    (hc : sparse k a g (10^j) h = true) : False := by
  induction k generalizing j a g h e u with
  | zero => simp [sparse] at hc
  | succ k ih =>
    let d := u%5
    let a' := a*g^d % modulus
    let g' := g^5 % modulus
    let e' := e + Lift.period j*d
    have hper : Lift.period (j+1) = Lift.period j * 5 := by
      unfold Lift.period
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj, Nat.add_sub_cancel]
    have he' : 80 ≤ e' := Nat.le_trans he (Nat.le_add_right _ _)
    have ha' : a' ≡ 2^e' [MOD modulus] := by
      refine (Nat.mod_modEq _ _).trans ((ha.mul (hg.pow _)).trans ?_)
      rw [← pow_mul,← pow_add]
    have hg' : g' ≡ 2^Lift.period (j+1) [MOD modulus] := by
      refine (Nat.mod_modEq _ _).trans ((hg.pow 5).trans ?_)
      rw [← pow_mul,hper]
    have heq : e + Lift.period j * u = e' + Lift.period (j+1)*(u/5) := by
      unfold e' d
      rw [hper,add_assoc,mul_assoc (Lift.period j) 5,← mul_add,Nat.mod_add_div]
    rw [heq] at hp
    have hl : 2^(e'+Lift.period (j+1)*(u/5)) ≡ 2^e' [MOD 10^(j+1)] := by
      apply (endings j _ _ (by omega) (by omega)).mpr
      simp only [Lift.period,Nat.add_sub_cancel,Nat.ModEq,Nat.add_mul_mod_self_left]
    have hnew := ((hp.take (by omega : j+1 ≤ 80)).congr (hl.trans
      (ha'.symm.of_dvd (pow_dvd_pow _ (by omega : j+1 ≤ 80))))) j (by omega)
    rw [sparse] at hc
    have hb := five_spec hc (Nat.mod_lt u (by decide))
    have hw' : weightFive (u/5) + (if d = 0 then 0 else 1) ≤ h := by
      rw [weightFive_step] at hw
      exact hw
    have hh : ¬ (d ≠ 0 ∧ h = 0) := by split at hw' <;> omega
    change (if d ≠ 0 ∧ h = 0 then true else decide (5 ≤ digit a' j) ||
      sparse k a' g' (10^j*10) (h - (if d = 0 then 0 else 1))) = true at hb
    rw [if_neg hh,decide_eq_false (not_le.mpr hnew),Bool.false_or,← pow_succ] at hb
    exact ih (by omega) (by omega) he' ha' hg' (by omega) hp hb

theorem sparse_large {r u h : ℕ} (hr : r = 1 ∨ r = 2) (hm : 80 ≤ r+4*u)
    (hw : weightFive u ≤ h) (hp : admissible (2^(r+4*u))) (hc : sparseRoot h r = true) :
    False := by
  have he : 80 ≤ r+4*5^79 := by have := shift_period 79; omega
  have heq : 2^(r+4*u) ≡ 2^(r+4*5^79+4*u) [MOD 10^80] := by
    apply (endings 79 _ _ hm (by omega)).mpr
    exact Nat.ModEq.add_right _ (by simp [Nat.ModEq])
  have hl : passesLow 80 (2^(r+4*u)) := fun i _ => hp i
  have ha := power_congr 2 187 (r+4*5^79) (by norm_num; omega)
  exact sparse_sound (j := 1) (k := 79) (by decide) (by decide)
    he ha (Nat.ModEq.refl 16) hw (hl.congr heq) hc

theorem sparse_of_check {h : ℕ} (hc : through h = true) (m : ℕ)
    (hw : weightFive (m/4) ≤ h) :
    admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  by_cases hs : m < 80
  · exact small m hs
  refine ⟨fun hp => ?_,by omega⟩
  have hr := units (by omega : 0 < m) hp
  rw [through,Bool.and_eq_true] at hc
  have hroot : sparseRoot h (m%4) = true := by
    rcases hr with h₁|h₂
    · rw [h₁]; exact hc.1
    · rw [h₂]; exact hc.2
  exact False.elim (sparse_large hr (by rw [Nat.mod_add_div]; omega) hw
    (by rw [Nat.mod_add_div]; exact hp) hroot)

/-- Translate a count of shifted exponents to the original decimal predicate. -/
theorem even_shift (m : ℕ) :
    (∀ i, Even (digit (2^(m+1)) i)) ↔ admissible (2^m) := by
  rw [pow_succ']
  simp_rw [Nat.even_iff]
  rw [doubling]
  exact forall_congr' (fun _ => by omega)

theorem even_list {m : ℕ}
    (h : admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10) :
    (∀ i, Even (digit (2^(m+1)) i)) ↔
      m+1 = 1 ∨ m+1 = 2 ∨ m+1 = 3 ∨ m+1 = 6 ∨ m+1 = 11 := by
  rw [even_shift,h]
  omega

end EvenPowerDigits.Search
