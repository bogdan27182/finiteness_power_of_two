import EvenPowerDigits.Search.Sparse

/-! Proposition 7.2. Nonzero runs in the base-five expansion of the
parameter for the smaller decimal alphabet. -/

namespace EvenPowerDigits

/-- Leading zeros above the most significant digit are ignored. -/
def oneTwo (x : ℕ) : Prop :=
  ∀ i, 10^i ≤ x → digit x i = 1 ∨ digit x i = 2

def runStarts (u : ℕ) : Set ℕ :=
  {i | u / 5^i % 5 ≠ 0 ∧ (i = 0 ∨ u / 5^(i-1) % 5 = 0)}

noncomputable def runs (u : ℕ) := (runStarts u).ncard

namespace Runs

theorem finite_starts (u : ℕ) : (runStarts u).Finite := by
  refine (Set.finite_Iio u).subset fun i hi => ?_
  by_contra! h
  have hh : u < 5^i := lt_of_le_of_lt (not_lt.mp h) (Nat.lt_pow_self (by decide))
  exact hi.1 (by simp [Nat.div_eq_of_lt hh])

theorem exp_form {m : ℕ} (hm : 0 < m) (h : oneTwo (2^m)) : m = 1 + 4*(m/4) := by
  have hs : admissible (2^m) := by
    intro i
    by_cases hi : 10^i ≤ 2^m
    · have := h i hi; omega
    · simp [digit, Nat.div_eq_of_lt (not_le.mp hi)]
  rcases units hm hs with hr|hr
  · rw [← hr,Nat.mod_add_div]
  · have hh := h 0 (by rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide))
    have hl := (endings 0 m 2 hm (by decide)).mpr hr
    change 2^m%10 = 4 at hl
    simp [digit,hl] at hh

/-- Uniqueness of a word over {1,2} in any specified residue modulo 2^j. -/
theorem unique {j x y : ℕ} (hc : x ≡ y [MOD 2^j])
    (hx : ∀ i < j, digit x i = 1 ∨ digit x i = 2)
    (hy : ∀ i < j, digit y i = 1 ∨ digit y i = 2) :
    x ≡ y [MOD 10^j] := by
  induction j generalizing x y with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ j ih =>
    have hp : x % 2 = y % 2 := hc.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
    have h₁ := hx 0 (Nat.succ_pos j)
    have h₂ := hy 0 (Nat.succ_pos j)
    simp only [digit,pow_zero,Nat.div_one] at h₁ h₂
    have hu : x%10 = y%10 := by omega
    have hcc : 10*(x/10) ≡ 10*(y/10) [MOD 2^(j+1)] := by
      apply Nat.ModEq.add_left_cancel' (x%10)
      rw [Nat.mod_add_div,hu,Nat.mod_add_div]
      exact hc
    have hc' : x/10 ≡ y/10 [MOD 2^j] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (show Nat.gcd (2^j) 5 = 1 from ((by decide : Nat.Coprime 2 5).pow_left j))
      apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      rw [← pow_succ',← mul_assoc,← mul_assoc]
      exact hcc
    have hs (z i : ℕ) : digit (z/10) i = digit z (i+1) := by
      simp only [digit,pow_succ',Nat.div_div_eq_div_mul]
    have h := ih hc' (fun i hi => by rw [hs]; exact hx _ (by omega))
      (fun i hi => by rw [hs]; exact hy _ (by omega))
    have h' : x%10 + 10*(x/10) ≡ x%10 + 10*(y/10) [MOD 10*10^j] :=
      (h.mul_left' 10).add_left _
    rwa [Nat.mod_add_div,hu,Nat.mod_add_div,← pow_succ'] at h'

theorem size (u : ℕ) : 10^u ≤ 2^(1+4*u) := by
  rw [pow_add,pow_mul]
  exact (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem same_low {u v : ℕ} (hle : u ≤ v) (hu : oneTwo (2^(1+4*u))) (hv : oneTwo (2^(1+4*v))) :
    u ≡ v [MOD 5^u] := by
  have hx : u+1 ≤ 1+4*u := by omega
  have hy : u+1 ≤ 1+4*v := by omega
  have hc : 2^(1+4*u) ≡ 2^(1+4*v) [MOD 2^(u+1)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hx)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ hy)).symm
  have he := unique hc
    (fun i hi => hu i ((Nat.pow_le_pow_right (by decide) (by omega : i ≤ u)).trans (size _)))
    (fun i hi => hv i ((Nat.pow_le_pow_right (by decide) (by omega : i ≤ v)).trans (size _)))
  exact Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
    (Nat.ModEq.add_left_cancel' 1 ((endings u _ _ hx hy).mp he))

theorem gap {u : ℕ} (h : 2 ≤ u) : u < 5^(u-1) := by
  induction u,h using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have he : u+1-1 = u-1+1 := by omega
    rw [he,pow_succ]; omega

theorem more {u v : ℕ} (hu : 2 ≤ u) (hv : u < v) (hc : u ≡ v [MOD 5^u]) : runs u < runs v := by
  have hg := gap hu
  have hs {i j : ℕ} (hi : i < j) (h : u ≡ v [MOD 5^j]) : u/5^i%5 = v/5^i%5 := by
    have he := h.of_dvd (show 5^i*5 ∣ 5^j by rw [← pow_succ]; exact pow_dvd_pow _ hi)
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self v,show u%_ = v%_ from he]
  have sub : runStarts u ⊆ runStarts v := by
    intro i hi
    have hi' : i < u := by
      by_contra! h
      exact hi.1 (by rw [Nat.div_eq_of_lt (hg.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : u-1 ≤ i)))] )
    simpa only [runStarts,Set.mem_ofPred,← hs hi' hc,← hs (by omega : i-1 < u) hc] using hi
  apply Set.ncard_lt_ncard _ (finite_starts v)
  apply (Set.ssubset_iff_of_subset sub).mpr
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hv.le).mp hc
  have hp : 0 < q := by
    by_contra! hh
    simp [Nat.eq_zero_of_le_zero hh] at hq
    omega
  obtain ⟨i,d,t,hd,hd',he,_⟩ := Search.split_weight q hp
  have heq : v = u + 5^(u+i)*(d+5*t) := by rw [pow_add,mul_assoc,← he]; omega
  have hu' (k : ℕ) (hk : u-1 ≤ k) : u/5^k = 0 :=
    Nat.div_eq_of_lt (hg.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have hc' : u ≡ v [MOD 5^(u+i)] := by rw [heq]; simp [Nat.ModEq]
  refine ⟨u+i,⟨?_,Or.inr ?_⟩,fun h => h.1 ?_⟩
  · rw [heq,Nat.add_mul_div_left _ _ (by positivity),hu' _ (by omega)]
    omega
  · rw [← hs (by omega : u+i-1 < u+i) hc',hu' _ (by omega)]
  · rw [hu' _ (by omega)]

end Runs

/-- Proposition 7.2, with no restriction on the lengths of the nonzero runs. -/
theorem bounded_runs (H : ℕ) :
    {u : ℕ | oneTwo (2^(1+4*u)) ∧ runs u ≤ H}.Finite := by
  let S := {u : ℕ | oneTwo (2^(1+4*u)) ∧ runs u ≤ H ∧ 2 ≤ u}
  have hs : (runs '' S).Finite := (Set.finite_Iic H).subset (by
    rintro _ ⟨u,hu,rfl⟩
    exact hu.2.1)
  have hi : Set.InjOn runs S := by
    intro u hu v hv he
    rcases lt_trichotomy u v with h|h|h
    · exact False.elim ((Runs.more hu.2.2 h (Runs.same_low h.le hu.1 hv.1)).ne he)
    · exact h
    · exact False.elim ((Runs.more hv.2.2 h (Runs.same_low h.le hv.1 hu.1)).ne he.symm)
  refine ((hs.of_finite_image hi).union (Set.finite_Iio 2)).subset ?_
  intro u hu
  by_cases h : 2 ≤ u
  · exact Or.inl ⟨hu.1,hu.2,h⟩
  · exact Or.inr (not_le.mp h)

end EvenPowerDigits
