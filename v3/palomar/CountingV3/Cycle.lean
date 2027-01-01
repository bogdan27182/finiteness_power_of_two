module

public import CountingV3.Fejer

@[expose] public section


/-! The two-block parametrization. The lower representative may exceed 10^s.
Only valid translated words are needed for the inclusion in this file. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits EvenPowerDigits.Lift
open scoped Classical

abbrev Pair := Σ _ : ℕ, ℕ

def packed (s J : ℕ) (r : Pair) : ℕ := r.1 + 10^s * (J / 10^s + r.2)
def upper (s J W : ℕ) := fiber s (upperCarry s W - ↑(J / 10^s))
def pairs (s J : ℕ) := (lowerWords s (J % 10^s)).sigma (fun W => upper s J W)

theorem split_pair (s J y : ℕ) (hy : y ∈ words (2*s))
    (h₂ : 2^(2*s) ∣ y+J) (h₅ : ¬ 5 ∣ y+J) (hs : 0 < s) :
    ∃ r ∈ pairs s J, packed s J r = y+J := by
  let W := J % 10^s + y % 10^s
  let V := y / 10^s
  have he : W + 10^s * (J / 10^s + V) = y + J := by
    unfold W V
    rw [mul_add]
    have := Nat.mod_add_div J (10^s)
    have := Nat.mod_add_div y (10^s)
    omega
  rw [← he] at h₂ h₅
  have hdiv : (2:ℤ)^(s+s) ∣ ((W+10^s*(J/10^s+V):ℕ):ℤ)-0 := by
    rw [sub_zero,← two_mul]
    exact_mod_cast h₂
  obtain ⟨hl,hu⟩ := ((upper_residue s s 0).choose_spec W (J/10^s+V)).mp hdiv
  rw [two_mul] at hy
  obtain ⟨h₁,h₃⟩ := (mem_words_split s s y).mp hy
  refine ⟨⟨W,V⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_image.mpr
    ⟨y % 10^s,mem_filter.mpr ⟨h₁,?_⟩,rfl⟩,?_⟩,mem_filter.mpr ⟨h₃,?_⟩⟩,he⟩
  · rw [sub_zero] at hl
    simpa [W,add_comm] using hl
  · intro hd
    exact h₅ (dvd_add hd (dvd_mul_of_dvd_left
      ((by decide : 5 ∣ (10:ℕ)).trans (dvd_pow_self _ hs.ne')) _))
  · unfold upperCarry
    rw [sub_sub_eq_add_sub,add_comm,← Nat.cast_add]
    exact hu

theorem packed_valid {s J : ℕ} (hs : 0 < s) {r : Pair} (hr : r ∈ pairs s J) :
    2^(2*s) ∣ packed s J r ∧ ¬ 5 ∣ packed s J r := by
  obtain ⟨hw,hv⟩ := mem_sigma.mp hr
  obtain ⟨hl,h₅⟩ := mem_filter.mp hw
  obtain ⟨x,hx,he⟩ := mem_image.mp hl
  have h₂ : (2:ℤ)^s ∣ (r.1:ℤ)-0 := by
    rw [← he, sub_zero, Nat.cast_add, add_comm, ← sub_neg_eq_add]
    exact (mem_filter.mp hx).2
  have hu := (mem_filter.mp hv).2
  rw [sub_sub_eq_add_sub,add_comm,← Nat.cast_add] at hu
  have hh := ((upper_residue s s 0).choose_spec r.1 (J/10^s+r.2)).mpr ⟨h₂,hu⟩
  rw [sub_zero,← two_mul] at hh
  unfold packed
  refine ⟨by exact_mod_cast hh,fun h => h₅ ?_⟩
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_left
    ((by decide : 5 ∣ (10:ℕ)).trans (dvd_pow_self _ hs.ne')) _)).mp h

/-- An exponent realizing a complete suffix. -/
def index (d W : ℕ) := if h : ∃ i : ℕ, d ≤ i ∧ 2^i ≡ W [MOD 10^d] then h.choose else 0

theorem realize {d W : ℕ} (hd : 0 < d) (h₂ : 2^d ∣ W) (h₅ : ¬ 5 ∣ W) :
    d ≤ index d W ∧ 2^(index d W) ≡ W [MOD 10^d] := by
  have h : ∃ i : ℕ, d ≤ i ∧ 2^i ≡ W [MOD 10^d] := by
    cases d with
    | zero => omega
    | succ k =>
      have he := (ending_iff k (W % 10^(k+1)) (Nat.mod_lt _ (by positivity))).mpr
        ⟨(Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) _)).mpr h₂,
         fun h => h₅ ((Nat.dvd_mod_iff
          ((by decide : 5 ∣ (10:ℕ)).trans (dvd_pow_self _ (Nat.succ_ne_zero k)))).mp h)⟩
      obtain ⟨i,hi,_⟩ := he
      exact ⟨_,Nat.le_add_right _ i.val,hi⟩
  rw [index,dif_pos h]
  exact h.choose_spec

theorem periodic {s a b : ℕ} (hs : 0 < s) (ha : s ≤ a) (hb : s ≤ b)
    (he : 2^a ≡ 2^b [MOD 10^s]) : a ≡ b [MOD period s] := by
  cases s with
  | zero => omega
  | succ k => exact (endings k a b ha hb).mp he

def idx (s J : ℕ) (r : Pair) := index (2*s) (packed s J r)

theorem idx_spec {s J : ℕ} (hs : 0 < s) {r : Pair} (hr : r ∈ pairs s J) :
    2*s ≤ idx s J r ∧ (2:ℤ)^idx s J r ≡ packed s J r [ZMOD 10^(2*s)] := by
  obtain ⟨h₂,h₅⟩ := packed_valid hs hr
  obtain ⟨hi,he⟩ := realize (by omega : 0 < 2*s) h₂ h₅
  exact ⟨hi,by unfold idx; exact_mod_cast (Int.natCast_modEq_iff.mpr he)⟩

/-- A fixed multiplier is absorbed by one shift for the entire interval. -/
theorem absorb {s m : ℕ} (hs : 0 < s) (hm : ¬ 5 ∣ m) :
    ∃ z : ℕ, ∀ n : ℕ, 2*s < n →
      2^(n-1+z) ≡ m*2^(n-1) [MOD 10^(2*s)] := by
  have h₅ : ¬ 5 ∣ 2^(2*s)*m := by
    intro h
    rcases (by decide : Nat.Prime 5).dvd_or_dvd h with he|he
    · exact (by decide : ¬ 5 ∣ (2:ℕ)) ((by decide : Nat.Prime 5).dvd_of_dvd_pow he)
    · exact hm he
  obtain ⟨hi,he⟩ := realize (by omega : 0 < 2*s) (dvd_mul_right _ _) h₅
  let i := index (2*s) (2^(2*s)*m)
  refine ⟨i-2*s,fun n hn => ?_⟩
  have he' := he.mul_left (2^(n-1-2*s))
  rw [← pow_add,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 2*s ≤ n-1),mul_comm (2^(n-1)) m] at he'
  rw [show n-1+(i-2*s) = n-1-2*s+i by unfold i; omega]
  exact he'

theorem cycle_hit {s n m z : ℕ} (hs : 0 < s) (hn : 2*s < n)
    (hz : 2^(n-1+z) ≡ m*2^(n-1) [MOD 10^(2*s)])
    {T : Finset ℕ} (ht : T ⊆ range (2*s)) (he : mask (2*s) (m*2^n) = T) :
    ∃ r ∈ pairs s (shift T), idx s (shift T) r ≡ n-1+z [MOD period (2*s)] := by
  obtain ⟨y,hy,hy'⟩ := mem_image.mp ((parity_pattern (by omega : 1 ≤ n) m ht).mp he)
  have hc : 2^(n-1+z) ≡ y + shift T [MOD 10^(2*s)] := by
    rw [hy']
    exact hz.trans (Nat.mod_modEq _ _).symm
  have h₂ := hc.dvd_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10:ℕ)) _)
  have h₅ := hc.dvd_iff ((by decide : 5 ∣ (10:ℕ)).trans (dvd_pow_self _ (by omega)))
  obtain ⟨r,hr,hpack⟩ := split_pair s _ y hy
    (h₂.mp (pow_dvd_pow _ (by omega))) (fun h => (by decide : ¬ 5 ∣ (2:ℕ))
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow (h₅.mpr h))) hs
  obtain ⟨hv,hw⟩ := packed_valid hs hr
  obtain ⟨hi,hh⟩ := realize (by omega : 0 < 2*s) hv hw
  rw [← hpack] at hc
  exact ⟨r,hr,periodic (by omega) hi (by omega) (hh.trans hc.symm)⟩

end
end CountingV3
