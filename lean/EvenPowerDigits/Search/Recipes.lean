import EvenPowerDigits.Search.Frontier

namespace EvenPowerDigits.Search.Recipes


open Finset Lift

/-!
Four versions of the digit update. The first takes a new CRT residue for
each candidate. The second uses just one residue and the stride for its
four siblings. The last two retain a modular power between steps.
-/

def byCRT (j e : ℕ) := 2^(j+1) * modPower (j+1) ((e:ℤ)-(j+1:ℕ)) / 10^j

theorem byCRT_eq (j e : ℕ) :
    byCRT j e = digit (R (j+1) e) j := by
  rw [byCRT,R_digit_top,crt (Nat.succ_pos _)]

def direct : Rule where
  start := 0
  step j e _ d := (decide (byCRT j (nextExp j e d) < 5),0)

theorem direct_ok : Correct direct (fun _ _ => 0) := by
  refine ⟨rfl,fun j _ e d _ => ?_⟩
  simp only [direct,byCRT_eq]

def byStride (j e d : ℕ) :=
  if j = 0 then byCRT j (nextExp j e d)
  else (byCRT j e + 18 * modPower 1 ((e:ℤ)-j) * d) % 10

theorem byStride_eq (j e d : ℕ) :
    byStride j e d = digit (R (j+1) (nextExp j e d)) j := by
  cases j with
  | zero => exact byCRT_eq _ _
  | succ j =>
    obtain ⟨D,h₂,_,h₅,h⟩ := stride (Nat.succ_pos j) e
    have hm : D ≡ 18 * modPower 1 ((e:ℤ)-(j+1:ℕ)) [ZMOD 10] := by
      simp only [Int.ModEq,Nat.succ_eq_add_one] at h₅ ⊢
      omega
    have hd := (h d).trans ((hm.mul_right (d:ℤ)).add_left _)
    have ht : digit (R (j+1+1) (e + period (j+1)*d)) (j+1) < 10 :=
      Nat.mod_lt _ (by decide)
    simp only [byStride, Nat.succ_ne_zero, if_false, byCRT_eq,nextExp,stepSize]
    have hn : digit (R (j+1+1) (e+period (j+1)*d)) (j+1) ≡
        digit (R (j+1+1) e) (j+1) + 18*modPower 1 ((e:ℤ)-(j+1:ℕ))*d [MOD 10] := by
      apply Int.natCast_modEq_iff.mp
      push_cast at *
      exact hd
    exact hn.symm.trans (Nat.mod_eq_of_lt ht)

def siblings : Rule where
  start := 0
  step j e _ d := (decide (byStride j e d < 5),0)

theorem siblings_ok : Correct siblings (fun _ _ => 0) := by
  refine ⟨rfl,fun j _ e d _ => ?_⟩
  simp only [siblings,byStride_eq]

def multiplier (B : ℕ) : ℕ → ℕ
  | 0 => 2 % B
  | 1 => 16 % B
  | j+2 => multiplier B (j+1) ^ 5 % B

theorem multiplier_eq (B j : ℕ) : multiplier B j = 2^stepSize j % B := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j
    · rfl
    rename_i j
    rw [multiplier,ih,stepSize,stepSize,P_next (Nat.succ_pos _),pow_mul,← Nat.pow_mod]

theorem multiply (B j d v : ℕ) :
    v * multiplier B j ^ d % B = v * (2^(stepSize j*d) % B) % B := by
  rw [multiplier_eq,pow_mul,Nat.mul_mod v (_^d),← Nat.pow_mod,← Nat.mul_mod,Nat.mul_mod_mod]

/-- The state modulo 5^81 in Section 8, including the inverse at the root. -/
def fivePower : Rule where
  start := modPower 81 (-1)
  step j _ z d :=
    let v := z * multiplier (5^81) j ^ d % 5^81
    (decide (2*(v % 5^(j+1)) < 5^(j+1)),modPower 81 (-1) * v % 5^81)

theorem fivePower_ok : Correct fivePower carry := by
  refine ⟨carry_root.symm,fun j hj e d _ => ?_⟩
  obtain ⟨h,h'⟩ := carry_step hj.le e (stepSize j*d)
  simp only [fivePower,multiply,nextExp,h,h']

/-- The fixed eighty-digit ending used in the second sparse search. -/
def decimal : Rule where
  start := power 2 187 (0 + period 80)
  step j _ z d :=
    let v := z * multiplier modulus j ^ d % modulus
    (decide (v / 10^j % 10 < 5),v)

theorem power_initial {e k : ℕ} (he : e+period 80 < 2^k) :
    power 2 k (e+period 80) = R 80 e := by
  exact power_spec _ _ _ he

theorem decimal_ok : Correct decimal (fun _ e => R 80 e) := by
  refine ⟨?_,fun j hj e d _ => ?_⟩
  · exact power_initial (e := 0) (k := 187) (by decide)
  have he : R 80 e * multiplier modulus j ^ d % modulus = R 80 (nextExp j e d) := by
    rw [multiply,R,R,nextExp,add_right_comm e (stepSize j*d),pow_add 2 (e + period 80)]
    exact (Nat.mul_mod _ _ _).symm
  have hc : R 80 (nextExp j e d) ≡ 2^(nextExp j e d + period 80) [MOD modulus] :=
    Nat.mod_modEq _ _
  simp only [decimal,he,digit_R hj hc]

end EvenPowerDigits.Search.Recipes
