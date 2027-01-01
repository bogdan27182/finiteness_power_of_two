module

public import ExplicitCore
public import EvenPowerDigits.Transfer

@[expose] public section


/-! Interpreting the finite calculations as inequalities on all integer
residues. The precision of the parent in the transfer may exceed the level
of the vector. -/

namespace EvenPowerDigits.Explicit

open Finset

theorem sweep_iff (p : ℕ → Bool) (n : ℕ) :
    sweep p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

theorem attained (g h : ℕ → ℕ) (n : ℕ) :
    (!sweep (fun i => g i != h i) n) = true ↔ ∃ i < n, g i = h i := by
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, sweep_iff, bne_iff_ne]
  push Not
  rfl

theorem inv_spec (t : ℕ) : (5:ℤ)*inverse (2^t) ≡ 1 [ZMOD 2^t] := by
  have hn : (2^t:ℕ) % 5 ≠ 0 :=
    mt Nat.dvd_of_mod_eq_zero (by
      intro hd
      exact (by decide : ¬5 ∣ (2:ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd))
  have hc : (2:ℕ)^t % 5 < 5 := Nat.mod_lt _ (by decide)
  apply Int.modEq_iff_dvd.mpr
  generalize he : (2:ℕ)^t = m at hn hc ⊢
  rw [show (2:ℤ)^t = m by exact_mod_cast he]
  unfold inverse
  interval_cases h : m % 5 <;> dsimp only
  · omega
  · change (m:ℤ) ∣ 1 - 5 * ↑((1 + 4 * m) / 5)
    exact ⟨-4, by omega⟩
  · change (m:ℤ) ∣ 1 - 5 * ↑((1 + 2 * m) / 5)
    exact ⟨-2, by omega⟩
  · change (m:ℤ) ∣ 1 - 5 * ↑((1 + 3 * m) / 5)
    exact ⟨-3, by omega⟩
  · change (m:ℤ) ∣ 1 - 5 * ↑((1 + 1 * m) / 5)
    exact ⟨-1, by omega⟩

def res (t : ℕ) (u : ℤ) := (u % 2^t).toNat

theorem cast_res (t : ℕ) (u : ℤ) : (res t u : ℤ) = u % 2^t :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (t : ℕ) (u : ℤ) : res t u < 2^t := by
  have h := Int.emod_lt_of_pos u (by positivity : 0 < (2:ℤ)^t)
  rw [← cast_res] at h
  exact_mod_cast h

theorem res_nat (t u : ℕ) : res t u = u % 2^t := by
  have h := cast_res t u
  rw [show (2:ℤ)^t = ↑((2:ℕ)^t) by simp, ← Int.natCast_emod] at h
  exact_mod_cast h

theorem res_eq {t : ℕ} {u : ℤ} {r : ℕ} (h : u ≡ r [ZMOD 2^t]) :
    res t u = r % 2^t := by rw [← res_nat]; exact congrArg Int.toNat h

theorem res_succ (t : ℕ) (u : ℤ) : res t u = res (t+1) u % 2^t := by
  apply res_eq
  rw [cast_res]
  exact (Int.mod_modEq _ _).symm.of_dvd (pow_dvd_pow _ (by omega))

theorem res_parity (t : ℕ) (u : ℤ) : (2:ℤ) ∣ u - res (t+1) u := by
  rw [cast_res]
  exact (dvd_pow_self _ (Nat.succ_ne_zero t)).trans (Int.mod_modEq _ _).dvd

noncomputable def weight (t : ℕ) (v : Array ℕ) (u : ℤ) : ℝ := entry v (res t u)

theorem parent_index {k t : ℕ} (hk : k ≥ t) (u : ℤ)
    (a : ℕ) (ha : a < 5) (hp : 2 ∣ u - a) :
    res t (parent k u a) =
      ((res (t+1) u / 2 + 2 * 2^t - a / 2) * inverse (2^t)) % 2^t := by
  let r := res (t+1) u
  let i := r / 2 + 2 * 2^t - a / 2
  have h : 10 * parent k u a + a ≡ (r:ℤ) [ZMOD 2^(t+1)] := by
    refine Int.ModEq.trans (b := u) ?_ ?_
    · exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (show t+1 ≤ k+2 by omega)).trans
        (parent_spec k hp))).symm
    · unfold r
      rw [cast_res]
      exact (Int.mod_modEq _ _).symm
  have hi : (2:ℤ) * i = (r:ℤ) - a + 2^(t+1)*2 := by
    have := res_parity t u
    have hm : 0 < (2:ℕ)^t := by positivity
    have hh : ((2^t : ℕ):ℤ) = 2^t := by simp
    unfold i r
    rw [pow_succ]
    omega
  have h' : (5:ℤ) * parent k u a ≡ (i:ℤ) [ZMOD 2^t] := by
    apply Int.ModEq.mul_left_cancel' (c := 2) (by decide)
    rw [hi, ← pow_succ', show 2*(5*parent k u a) = 10*parent k u a + a - a by ring]
    exact (h.sub_right (a:ℤ)).trans (by simp [Int.ModEq])
  apply res_eq
  rw [Nat.cast_mul]
  have hb := (inv_spec t).mul_left (parent k u a)
  rw [mul_one, ← mul_assoc, mul_comm (parent k u a) 5] at hb
  exact hb.symm.trans (h'.mul_right _)

theorem row_eq (v : Array ℕ) {k t : ℕ} (hk : k ≥ t) (u : ℤ) :
    transfer k (weight t v) u = (row v (2^t) (inverse (2^t)) (res (t+1) u) : ℝ) := by
  have he (a : ℕ) (ha : a < 5) (hp : 2 ∣ u - a) :
      weight t v (parent k u a) =
      (entry v (((res (t+1) u / 2 + 2 * 2^t - a / 2) * inverse (2^t)) % 2^t) : ℝ) := by
    unfold weight
    rw [parent_index hk u a ha hp]
  have hu := res_parity t u
  unfold transfer row
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  by_cases hp : res (t+1) u % 2 = 0
  · have h0 := he 0 (by decide) (by omega)
    have h2 := he 2 (by decide) (by omega)
    have h4 := he 4 (by decide) (by omega)
    norm_num only at h0 h2 h4 ⊢
    simp only [if_pos hp, if_pos (show 2 ∣ u - (0:ℤ) by omega),
      if_neg (show ¬2 ∣ u - (1:ℤ) by omega),
      if_pos (show 2 ∣ u - (2:ℤ) by omega), if_neg (show ¬2 ∣ u - (3:ℤ) by omega),
      if_pos (show 2 ∣ u - (4:ℤ) by omega), h0, h2, h4, Nat.sub_zero]
    push_cast
    ring
  · have h1 := he 1 (by decide) (by omega)
    have h3 := he 3 (by decide) (by omega)
    norm_num only at h1 h3 ⊢
    simp only [if_neg hp, if_neg (show ¬2 ∣ u - (0:ℤ) by omega),
      if_pos (show 2 ∣ u - (1:ℤ) by omega), if_neg (show ¬2 ∣ u - (2:ℤ) by omega),
      if_pos (show 2 ∣ u - (3:ℤ) by omega), if_neg (show ¬2 ∣ u - (4:ℤ) by omega), h1, h3, Nat.sub_zero]
    push_cast
    ring


/-- The arrays used to measure imbalance are the actual decimal word counts. -/
theorem counts_eq (t : ℕ) (u : ℤ) :
    (f t u : ℝ) = weight t (counts t) u := by
  induction t generalizing u with
  | zero => simp [f, wordSum, hit, weight, res, counts, entry]
  | succ t ih =>
    rw [transfer_f t t le_rfl, show (fun v => (f t v : ℝ)) = weight t (counts t)
      from funext ih, row_eq _ (le_refl t)]
    unfold weight
    have hu := res_lt (t+1) u
    rw [pow_succ'] at hu
    simp [counts,entry,hu]

end EvenPowerDigits.Explicit
