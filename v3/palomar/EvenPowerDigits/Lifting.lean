module

public import EvenPowerDigits.ClassSize

@[expose] public section


/-! The period at depth s fixes the first s digits. At depth s+w it
induces an affine change on the next w digits. -/

namespace EvenPowerDigits.Lift

open Finset

theorem prime5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)

theorem unit_mul {a b : ℤ} (ha : ¬5 ∣ a) (hb : ¬5 ∣ b) : ¬5 ∣ a*b :=
  fun h => (prime5.dvd_or_dvd h).elim ha hb

theorem unit_pow {a : ℤ} (ha : ¬5 ∣ a) (n : ℕ) : ¬5 ∣ a^n :=
  fun h => ha (prime5.dvd_of_dvd_pow h)

theorem unit_two (n : ℕ) : ¬(5:ℤ) ∣ 2^n := unit_pow (by decide) n

theorem inverse {c : ℤ} (hc : ¬ 5 ∣ c) (w : ℕ) (hw : 0 < w) :
    ∃ L : ℤ, ¬ 5 ∣ L ∧ L*c ≡ 1 [ZMOD 5^w] := by
  obtain ⟨L,k,h⟩ := (prime5.coprime_iff_not_dvd.mpr hc).symm.pow_right (n := w)
  have he : L*c ≡ 1 [ZMOD 5^w] := by
    refine Int.modEq_iff_dvd.mpr ⟨k, ?_⟩
    linear_combination -h
  refine ⟨L, fun hd => ?_,he⟩
  have hd' := (he.of_dvd (dvd_pow_self _ hw.ne')).dvd_iff.mp (dvd_mul_of_dvd_left hd _)
  exact (by decide : ¬(5:ℤ) ∣ 1) hd'

def period (s : ℕ) := 4*5^(s-1)

theorem period_iff {s : ℕ} (hs : 0 < s) (p : ℕ) :
    (2:ℤ)^p ≡ 1 [ZMOD 5^s] ↔ period s ∣ p := by
  have he : (2:ℤ)^p ≡ 1 [ZMOD 5^s] ↔ (2:ℤ)^(s+p) ≡ 2^s [ZMOD 10^s] := by
    rw [pow_add, show (10:ℤ) = 2*5 by decide, mul_pow]
    constructor
    · intro h
      simpa using (show (2:ℤ)^s * 2^p ≡ 2^s * 1 [ZMOD 2^s * 5^s] from h.mul_left')
    · intro h
      exact Int.ModEq.mul_left_cancel' (by positivity : (2:ℤ)^s ≠ 0) (by rwa [mul_one])
  rw [he]
  have h := endings (s-1) (s+p) s (by omega) (by omega)
  rw [show s-1+1=s by omega] at h
  change (2^(s+p) ≡ 2^s [MOD 10^s]) ↔ _ at h
  rw [← Int.natCast_modEq_iff] at h
  push_cast at h
  rw [h, ← Nat.modEq_zero_iff_dvd]
  unfold period
  exact ⟨fun h => Nat.ModEq.add_left_cancel' s (by simpa using h),
    fun h => by simpa using h.add_left s⟩

theorem period_unit {s : ℕ} (hs : 0 < s) :
    ∃ H : ℤ, ¬ 5 ∣ H ∧ (2:ℤ)^(period s) = 1 + 5^s * H := by
  obtain ⟨H,h⟩ := Int.modEq_iff_dvd.mp ((period_iff hs _).mpr (dvd_refl _)).symm
  refine ⟨H,?_,by linarith⟩
  rintro ⟨k,hk⟩
  have hd : period (s+1) ∣ period s := by
    apply (period_iff (by omega) _).mp
    symm
    rw [Int.modEq_iff_dvd, h, hk, pow_succ]
    exact ⟨k,by ring⟩
  have hl := Nat.le_of_dvd (by unfold period; positivity) hd
  have he : period (s+1) = period s * 5 := by
    unfold period
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hs, Nat.add_sub_cancel]
  have : 0 < period s := by unfold period; positivity
  omega

def tri : ℕ → ℤ
  | 0 => 0
  | n+1 => tri n + n

theorem tri_eq (n : ℕ) : 2*tri n = (n:ℤ)^2 - n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri, Nat.cast_succ]
    linear_combination ih

theorem expansion (z : ℤ) (t : ℕ) :
    ∃ r : ℤ, (1+z)^t = 1 + z*t + z^2 * tri t + z^3*r := by
  induction t with
  | zero => exact ⟨0,by simp [tri]⟩
  | succ t ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨tri t + r * (1+z), ?_⟩
    rw [pow_succ, hr, tri, Nat.cast_succ]
    ring

theorem shift_congr {s w m : ℕ} (hw : w ≤ s) (hm : s+w ≤ m)
    {H : ℤ} (he : (2:ℤ)^period s = 1+5^s*H) (t : ℕ) :
    (2:ℤ)^(m + period s*t) ≡ 2^m + 10^s * (2^(m-s)*H*t) [ZMOD 10^(s+w)] := by
  obtain ⟨r,hr⟩ := expansion (5^s * H) t
  rw [pow_add (2:ℤ), pow_mul, he, hr]
  have hdiv : (10:ℤ)^(s+w) ∣ 2^m * (5^s)^2 := by
    rw [show (10:ℤ) = 2*5 by decide, mul_pow, ← pow_mul]
    exact mul_dvd_mul (pow_dvd_pow _ hm) (pow_dvd_pow _ (by omega))
  have hl : (10:ℤ)^s * (2^(m-s)*H*t) = 2^m * (5^s*H*t) := by
    rw [show (10:ℤ) = 2*5 by decide, mul_pow,
      show (2:ℤ)^m = 2^s*2^(m-s) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    ring
  rw [hl]
  symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨k * (H^2 * tri t + 5^s * H^3 * r), ?_⟩
  linear_combination (H^2 * tri t + 5^s * H^3 * r)*hk

theorem upper_congr {s w m : ℕ} (hw : w ≤ s) (hm : s+w ≤ m)
    {H : ℤ} (he : (2:ℤ)^period s = 1+5^s*H) (t : ℕ) (τ : ℤ) :
    ((2:ℤ)^(m + period s*t) - τ) / 10^s ≡
      (2^m-τ) / 10^s + 2^(m-s)*H*t [ZMOD 10^w] := by
  have hc := upper_digits_congr ((shift_congr hw hm he t).sub_right τ)
  rwa [add_sub_right_comm, Int.add_mul_ediv_left _ _ (by positivity)] at hc

theorem param_window {l s w a : ℕ} (hs : 0 < s) (hj : s+w = l+1)
    {n : ℕ} (hn : n ∈ window l) (ha : n % period s = a) :
    ∃ m : ℕ, 5^l ≤ m ∧ m < 5^l + period s ∧ m % period s = a ∧
      ∀ k : ℕ, k ∈ window l ∧ k % period s = a ↔
        ∃ t < 5^w, k = m + period s*t := by
  have hn' := (mem_Ico.mp hn).1
  have hp : 0 < period s := by unfold period; positivity
  have he : 5^(l+1) = 5^l + period s * 5^w := by
    unfold period
    rw [mul_assoc, ← pow_add, show s-1+w=l by omega, pow_succ]
    ring
  let m := 5^l + (n-5^l) % period s
  have hm : 5^l ≤ m := Nat.le_add_right _ _
  have hm' : m < 5^l + period s := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  have hma : m % period s = a := by
    rw [← ha]
    have hc := (Nat.mod_modEq (n-5^l) (period s)).add_left (5^l)
    rwa [Nat.add_sub_of_le hn'] at hc
  refine ⟨m,hm,hm',hma,fun k => ?_⟩
  rw [window, mem_Ico, he]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hk⟩
    have hc : m ≡ k [MOD period s] := hma.trans hk.symm
    have hmk := hc.le_of_lt_add (by omega)
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hmk).mp hc
    exact ⟨t,(Nat.mul_lt_mul_left hp).mp (by omega),by omega⟩
  · rintro ⟨t,ht,rfl⟩
    have hb := Nat.mul_le_mul_left (period s) (show t+1 ≤ 5^w from ht)
    rw [Nat.mul_succ] at hb
    exact ⟨⟨by omega,by omega⟩, by rw [Nat.add_mul_mod_self_left,hma]⟩

def param (w : ℕ) (L V : ℤ) (X : ℕ) : ℕ :=
  (L*((X:ℤ)-V) % 5^w).toNat

theorem param_lt (w : ℕ) (L V : ℤ) (X : ℕ) : param w L V X < 5^w := by
  have h := Int.emod_lt_of_pos (L*((X:ℤ)-V)) (by positivity : 0 < (5:ℤ)^w)
  exact (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (by push_cast; exact h)

theorem param_congr (w : ℕ) (L V : ℤ) (X : ℕ) :
    (param w L V X : ℤ) ≡ L*((X:ℤ)-V) [ZMOD 5^w] := by
  unfold param
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.mod_modEq _ _

theorem param_iff {w X t : ℕ} {D L V : ℤ} (ht : t < 5^w)
    (hd : (2:ℤ)^w ∣ D) (hl : L*D ≡ 1 [ZMOD 5^w]) :
    (X:ℤ) ≡ V + D*t [ZMOD 10^w] ↔
      (2:ℤ)^w ∣ (X:ℤ)-V ∧ t = param w L V X := by
  have hc : IsCoprime ((2:ℤ)^w) (5^w) :=
    ((prime5.coprime_iff_not_dvd.mpr (by decide : ¬ (5:ℤ) ∣ 2)).symm.pow_left).pow_right
  have hD : D*t ≡ 0 [ZMOD 2^w] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd _)
  have hp := param_congr w L V X
  rw [show (10:ℤ) = 2*5 by decide, mul_pow]
  constructor
  · intro h
    have hh := (h.of_mul_right (5^w)).trans (hD.add_left V)
    rw [add_zero] at hh
    refine ⟨Int.modEq_iff_dvd.mp hh.symm, ?_⟩
    have he := ((h.of_mul_left (2^w)).sub_right V).mul_left L
    rw [add_sub_cancel_left, ← mul_assoc] at he
    have hh' := (hp.trans he).trans (hl.mul_right t)
    rw [one_mul] at hh'
    apply Nat.ModEq.eq_of_lt_of_lt _ ht (param_lt _ _ _ _)
    apply Int.natCast_modEq_iff.mp
    simpa using hh'.symm
  · rintro ⟨h2,rfl⟩
    have hh : (X:ℤ) ≡ V [ZMOD 2^w] := (Int.modEq_iff_dvd.mpr h2).symm
    have h5 := hp.mul_left D
    rw [← mul_assoc, mul_comm D L] at h5
    have hh' := ((h5.trans (hl.mul_right ((X:ℤ)-V))).add_left V)
    rw [one_mul, add_sub_cancel] at hh'
    apply Int.modEq_iff_dvd.mpr
    apply hc.mul_dvd _ (Int.modEq_iff_dvd.mp hh'.symm)
    exact Int.modEq_iff_dvd.mp (hh.trans (by simpa using hD.symm.add_left V))

end EvenPowerDigits.Lift
