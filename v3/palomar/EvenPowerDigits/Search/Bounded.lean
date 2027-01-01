module

public import SearchCore
public import EvenPowerDigits.Lifting

@[expose] public section


/-!
Theorem 1.6. Soundness of the search computed in SearchCore.lean.
The proof of the implication does not depend on the evaluation method.
-/

namespace EvenPowerDigits

def admissible (x : ℕ) : Prop := ∀ i, digit x i < 5

namespace Search

/-- Only indices strictly below k are tested. -/
def passesLow (k x : ℕ) : Prop := ∀ i < k, digit x i < 5

theorem passesLow.take {k j x : ℕ} (h : passesLow k x) (hj : j ≤ k) :
    passesLow j x := fun i hi => h i (hi.trans_le hj)

theorem passesLow.congr {k x y : ℕ} (h : passesLow k x) (he : x ≡ y [MOD 10^k]) :
    passesLow k y := by
  intro i hi
  have hh := he.of_dvd (show 10^i*10 ∣ 10^k by rw [← pow_succ]; exact pow_dvd_pow _ hi)
  have heq : digit x i = digit y i := by
    unfold digit
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, show x % _ = y % _ from hh]
  rw [← heq]
  exact h i hi

theorem passesLow.drop {s j x : ℕ} (h : passesLow (s+j) x) :
    passesLow j (x / 10^s) := by
  intro i hi
  unfold digit
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact h (s+i) (by omega)

theorem passesLow.tail {k x : ℕ} (h : passesLow (k+1) x) : passesLow k (x/10) := by
  rw [add_comm k 1] at h
  exact h.drop

theorem passesLow.first {k x : ℕ} (h : passesLow (k+1) x) : x%10 < 5 := by
  simpa [digit] using h 0 (Nat.succ_pos k)

theorem bad_false {k x : ℕ} (h : passesLow k x) : bad k x = false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [bad, Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (not_le.mpr h.first), ih h.tail⟩

theorem power_spec (x k t : ℕ) (ht : t < 2^k) : power x k t = x^t % modulus := by
  induction k generalizing t with
  | zero =>
    simp at ht
    subst t
    rfl
  | succ k ih =>
    rw [power, ih (t/2) (by rw [pow_succ] at ht; omega)]
    have h : x^(t/2)%modulus * (x^(t/2)%modulus) ≡ x^(t/2+t/2) [MOD modulus] := by
      rw [pow_add]
      exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    simp only [beq_iff_eq]
    split
    · exact h.trans (by rw [show t/2 + t/2 = t by omega])
    · exact (h.mul_right x).trans (by rw [← pow_succ, show t/2 + t/2 + 1 = t by omega])

theorem power_congr (x k t : ℕ) (ht : t < 2^k) :
    power x k t ≡ x^t [MOD modulus] := by
  rw [power_spec _ _ _ ht]
  exact Nat.mod_modEq _ _

theorem five_spec {f : ℕ → Bool} (h : five f = true) {d : ℕ} (hd : d < 5) : f d = true := by
  simp only [five, Bool.and_eq_true] at h
  interval_cases d <;> tauto

theorem lastTest_false {a g t : ℕ} (ht : t < 65536000) (h : passesLow 80 (a*g^t)) :
    lastTest a g t = false := by
  have h₁ := (power_congr g 26 t (by omega)).symm.mul_left a
  have h₂ := h.congr (h₁.trans (Nat.mod_modEq _ _).symm)
  exact bad_false (passesLow.drop (s := 38) (j := 42) h₂)

private theorem eq_zero {p u t : ℕ} (hp : 65536000 ≤ p) (ht : u+p*t < 65536000) :
    t = 0 := by
  by_contra ht'
  have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero ht')
  omega

/-- After reading d = t mod 5 the remaining digits are given by
(x+d*v)/10 + (v/2)*(t/5). The division of the slope is exact. -/
theorem walk_sound {a g k x v u p t : ℕ} (hv : 2^k ∣ v)
    (ht : u+p*t < 65536000) (hx : passesLow k (x+v*t))
    (hf : lastTest a g (u+p*t) = false) (hw : walk a g k x v u p = true) : False := by
  induction k generalizing x v u p t with
  | zero =>
    rw [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [eq_zero hw.1 ht, mul_zero, add_zero, hw.2] at hf
    contradiction
  | succ k ih =>
    rw [walk] at hw
    split at hw
    next hp =>
      have := eq_zero hp ht
      subst t
      simp only [mul_zero,add_zero] at hx hf
      rw [bad_false hx,hf] at hw
      contradiction
    next hp =>
      have h := five_spec hw (Nat.mod_lt t (by decide))
      dsimp only at h
      have h₀ : 2 ∣ v := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hv
      have hv' : 2^k ∣ v/2 := (Nat.dvd_div_iff_mul_dvd h₀).mpr (by rwa [← pow_succ'])
      have he : x+v*t = x + t%5*v + 10*(v/2*(t/5)) := by
        calc
          _ = x+v*(t%5+5*(t/5)) := by rw [Nat.mod_add_div]
          _ = x+t%5*v+5*((v/2*2)*(t/5)) := by rw [Nat.div_mul_cancel h₀]; ring
          _ = _ := by ring
      rw [he] at hx
      have hd := hx.first
      rw [Nat.add_mul_mod_self_left] at hd
      have hx' := hx.tail
      rw [Nat.add_mul_div_left _ _ (by decide)] at hx'
      have hi : u+p*t = u+t%5*p + 5*p*(t/5) := by
        calc
          _ = u+p*(t%5+5*(t/5)) := by rw [Nat.mod_add_div]
          _ = _ := by ring
      rw [hi] at ht hf
      have hl : u+t%5*p < 65536000 := by omega
      simp only [decide_eq_false (not_le.mpr hd),decide_eq_false (not_le.mpr hl),
        Bool.false_or] at h
      exact ih hv' ht hx' hf h

theorem affine_mod {a g : ℕ} (ha : 2^80 ∣ a) (hg : g ≡ 1 [MOD 5^19]) (t : ℕ) :
    a*g^t ≡ a + a*(g-1)*t [MOD 10^38] := by
  have hp : 1 ≤ g := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero (by omega : g ≤ 0)
    subst g
    exact (by decide : ¬ 0 ≡ 1 [MOD 5^19]) hg
  have hdiv : 5^19 ∣ g-1 := (Nat.modEq_iff_dvd' hp).mp hg.symm
  have ha' : 2^38 ∣ a := (pow_dvd_pow _ (by decide : 38 ≤ 80)).trans ha
  have hd : 10^38 ∣ a * ((g-1)*(g-1)) := by
    rw [show (10:ℕ)^38 = 2^38*(5^19*5^19) by decide]
    exact Nat.mul_dvd_mul ha' (Nat.mul_dvd_mul hdiv hdiv)
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [pow_succ g, ← mul_assoc]
    refine (ih.mul_right g).trans ?_
    have he : (a+a*(g-1)*t)*g = a*((g-1)*(g-1))*t + (a+a*(g-1)*(t+1)) := by
      calc
        _ = (a+a*(g-1)*t)*((g-1)+1) := by rw [Nat.sub_add_cancel hp]
        _ = _ := by ring
    rw [he]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd t)).add_right
      (a+a*(g-1)*(t+1))

theorem affine_sound {a g t : ℕ} (ha : 2^80 ∣ a) (hg : g ≡ 1 [MOD 5^19])
    (ht : t < 65536000) (h : passesLow 80 (a*g^t)) (hw : affine a g = true) : False := by
  have hd : 5^19 ∣ g-1 := by
    by_cases hp : 1 ≤ g
    · exact (Nat.modEq_iff_dvd' hp).mp hg.symm
    · rw [show g-1 = 0 by omega]; exact dvd_zero _
  let v := a*(g-1) % 10^38
  have hv : 10^19 * 2^19 ∣ v := by
    refine (Nat.dvd_mod_iff (by decide : 10^19 * 2^19 ∣ 10^38)).mpr ?_
    rw [show (10:ℕ)^19 * 2^19 = 2^38 * 5^19 by decide]
    exact Nat.mul_dvd_mul ((pow_dvd_pow _ (by decide : 38 ≤ 80)).trans ha) hd
  have hv' : 10^19 ∣ v := (dvd_mul_right _ _).trans hv
  have he : a*g^t ≡ a%10^38 + v*t [MOD 10^38] :=
    (affine_mod ha hg t).trans ((Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right _)).symm
  have hx := (passesLow.drop (s := 19) (j := 19) ((h.take (by decide : 38 ≤ 80)).congr he))
  rw [show v*t = 10^19*(v/10^19*t) by rw [← mul_assoc,Nat.mul_div_cancel' hv'],
    Nat.add_mul_div_left _ _ (by decide)] at hx
  exact walk_sound (k := 19) (p := 1) (u := 0) (t := t) (v := v/10^19)
    ((Nat.dvd_div_iff_mul_dvd hv').mpr hv) (by simpa) hx (by simpa using lastTest_false ht h) hw

/-- Reading one base-five digit partitions all admissible parameters. -/
theorem lift_sound {a g j k t : ℕ} (hj : 0 < j) (hs : j+k = 19)
    (ha : 2^80 ∣ a) (hg : g ≡ 2^Lift.period j [MOD modulus])
    (ht : t < 65536000 * 5^k) (h : passesLow 80 (a*g^t))
    (hw : lift k a g (10^j) = true) : False := by
  induction k generalizing j a g t with
  | zero =>
    simp only [Nat.add_zero] at hs
    subst j
    have he : 2^Lift.period 19 ≡ 1 [MOD 5^19] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact (Lift.period_iff (by decide : 0 < 19) _).mpr (dvd_refl _)
    exact affine_sound ha ((hg.of_dvd (by decide : 5^19 ∣ modulus)).trans he)
      (by simpa using ht) h hw
  | succ k ih =>
    let d := t%5
    let a' := a*g^d % modulus
    let g' := g^5 % modulus
    have he : a' * g'^(t/5) ≡ a * g^t [MOD modulus] := by
      refine ((Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)).trans ?_
      rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
    have hg' : g' ≡ 2^Lift.period (j+1) [MOD modulus] := by
      refine (Nat.mod_modEq _ _).trans ((hg.pow 5).trans ?_)
      rw [← pow_mul, show Lift.period j * 5 = Lift.period (j+1) by
        unfold Lift.period; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj,
          Nat.add_sub_cancel]]
    have ha' : 2^80 ∣ a' :=
      (Nat.dvd_mod_iff (by decide : 2^80 ∣ modulus)).mpr (dvd_mul_of_dvd_left ha _)
    have h' := h.congr he.symm
    have hlo : a' * g'^(t/5) ≡ a' [MOD 10^(j+1)] := by
      have hc : g' ≡ 1 [MOD 5^(j+1)] := by
        refine (hg'.of_dvd ((pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans
          (pow_dvd_pow _ (show j+1 ≤ 80 by omega)))).trans ?_
        apply Int.natCast_modEq_iff.mp
        push_cast
        exact (Lift.period_iff (by omega : 0 < j+1) _).mpr (dvd_refl _)
      rw [show (10:ℕ) = 2*5 by decide, mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul
        (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)]
      have h2 := (pow_dvd_pow 2 (show j+1 ≤ 80 by omega)).trans ha'
      exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h2 _)).trans
        (Nat.modEq_zero_iff_dvd.mpr h2).symm, by simpa using (hc.pow (t/5)).mul_left a'⟩
    have hd := ((h'.take (by omega : j+1 ≤ 80)).congr hlo) j (by omega)
    rw [lift] at hw
    have hb := five_spec hw (Nat.mod_lt t (by decide))
    change (decide (5 ≤ a' / 10^j % 10) || lift k a' g' (10^j*10)) = true at hb
    unfold digit at hd
    rw [decide_eq_false (not_le.mpr hd), Bool.false_or, ← pow_succ] at hb
    exact ih (by omega) (by omega) ha' hg' (by rw [pow_succ, ← mul_assoc] at ht; omega) h' hb

theorem root_sound {m : ℕ} (hm : 80 ≤ m) (hm' : m ≤ 10^21)
    (h : passesLow 80 (2^m)) (hw : root ((m-80)%1562500) = true) : False := by
  let i := (m-80)%1562500
  let t := (m-80)/1562500
  have hi : i < 1562500 := Nat.mod_lt _ (by decide)
  have he : 80+i+1562500*t = m := by unfold i t; omega
  have ht : t < 65536000 * 5^10 := by omega
  let a := power 2 21 (80+i)
  let g := power 2 21 1562500
  have ha : a ≡ 2^(80+i) [MOD modulus] := power_congr _ _ _ (by omega)
  have hg : g ≡ 2^1562500 [MOD modulus] := power_congr _ _ _ (by decide)
  have ha' : 2^80 ∣ a := (ha.dvd_iff (by decide : 2^80 ∣ modulus)).mpr
    (pow_dvd_pow _ (by omega))
  have hfull : a*g^t ≡ 2^m [MOD modulus] := by
    refine (ha.mul (hg.pow t)).trans ?_
    rw [← pow_mul, ← pow_add, he]
  have hl : 2^m ≡ 2^(80+i) [MOD 10^9] := by
    apply (endings 8 _ _ (by omega) (by omega)).mpr
    change m % 1562500 = (80+i)%1562500
    omega
  have hh := (h.take (by decide : 9 ≤ 80)).congr (hl.trans
    (ha.symm.of_dvd (by decide : 10^9 ∣ modulus)))
  rw [root, if_neg (not_le.mpr hi)] at hw
  change (bad 9 a || lift 10 a g (10^9)) = true at hw
  rw [bad_false hh,Bool.false_or] at hw
  have hg' : g ≡ 2^Lift.period 9 [MOD modulus] := by
    rw [show Lift.period 9 = 1562500 by decide]
    exact hg
  exact lift_sound (j := 9) (k := 10) (by decide) (by decide)
    ha' hg' ht (h.congr hfull.symm) hw

theorem region_spec {k j : ℕ} (h : region k j = true) (i : ℕ)
    (hl : j * 2^k ≤ i) (hr : i < (j+1) * 2^k) : root i = true := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero,mul_one] at hl hr
    rw [show i = j by omega]
    exact h
  | succ k ih =>
    rw [region, Bool.and_eq_true] at h
    rw [pow_succ] at hl hr
    by_cases hm : i < (j*2+1)*2^k
    · exact ih h.1 (by linarith) hm
    · exact ih h.2 (le_of_not_gt hm) (by linarith)

theorem low_iff {k x : ℕ} (hx : x < 10^k) : passesLow k x ↔ admissible x := by
  constructor
  · intro h i
    by_cases hi : i < k
    · exact h i hi
    · have hlt : x < 10^i :=
        hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [digit, Nat.div_eq_of_lt hlt]
  · exact fun h i _ => h i

theorem bad_iff {k x : ℕ} : bad k x = false ↔ passesLow k x := by
  refine ⟨?_,bad_false⟩
  induction k generalizing x with
  | zero => simp [passesLow]
  | succ k ih =>
    rw [bad,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    rintro ⟨h,h'⟩ (_|i) hi
    · simpa [digit] using (not_le.mp h)
    · rw [digit, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih h' i (by omega)

/-- Direct verification of every small exponent, including zero. -/
theorem small (m : ℕ) (hm : m < 80) :
    admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  have hx : 2^m < 10^80 := (Nat.pow_le_pow_right (by decide : 0 < 2) hm.le).trans_lt (by decide)
  rw [← low_iff hx, ← bad_iff]
  have hh : ∀ i : Fin 80, bad 80 (2^i.val) = false ↔
      i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 10 := by decide +kernel
  exact hh ⟨m,hm⟩

/-- Kernel-checked reduction to the explicit, independent Boolean computation. -/
theorem bounded_of_region (hw : region 21 0 = true) (m : ℕ) (hm : m ≤ 10^21) :
    admissible (2^m) ↔ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 10 := by
  by_cases hs : m < 80
  · exact small m hs
  have hi := region_spec hw ((m-80)%1562500) (by simp) (by norm_num; omega)
  exact ⟨fun h => False.elim (root_sound (by omega) hm (fun i _ => h i) hi), by omega⟩

end Search
end EvenPowerDigits
