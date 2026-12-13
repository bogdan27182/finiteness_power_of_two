import EvenPowerDigits.Attained

/-! No eventually periodic path, with the units position read first. -/

namespace EvenPowerDigits.Questions

open Finset

abbrev Digits := List (Fin 5)

def val (w : Digits) := Nat.ofDigits 10 (w.map Fin.val)

theorem val_append (a b : Digits) : val (a ++ b) = val a + 10^a.length * val b := by
  simp [val,Nat.ofDigits_append]

theorem val_mem (a : Digits) : val a ∈ words a.length := by
  induction a with
  | nil => simp [words,val]
  | cons d a ih =>
    have hd := d.isLt
    have he : val (d::a) = d.val + 10*val a := by simp [val,Nat.ofDigits]
    rw [List.length_cons,he,mem_words_succ,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : d.val < 10),Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by omega : d.val < 10),zero_add]
    exact ⟨hd,ih⟩

def good (w : Digits) : Prop := admissibleEnd w.length (val w)

theorem good_prefix {a b : Digits} (ha : a ≠ []) (h : good (a++b)) : good a := by
  obtain ⟨_,h₂,h₅⟩ := h
  rw [val_append,List.length_append] at h₂
  rw [val_append] at h₅
  have hd : 2^a.length ∣ 10^a.length*val b :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _
  have hh : 5 ∣ 10^a.length*val b := dvd_mul_of_dvd_left
    ((by decide : 5 ∣ 10).trans (dvd_pow_self _ (List.length_pos_iff.mpr ha).ne')) _
  exact ⟨val_mem _,(Nat.dvd_add_iff_left hd).mpr
    ((pow_dvd_pow 2 (Nat.le_add_right _ _)).trans h₂),fun h => h₅ (dvd_add h hh)⟩

def copies (b : Digits) (k : ℕ) := (List.replicate k b).flatten

theorem copies_succ (b : Digits) (k : ℕ) : copies b (k+1) = b ++ copies b k := by
  simp [copies,List.replicate_succ]

theorem copies_succ' (b : Digits) (k : ℕ) : copies b (k+1) = copies b k ++ b := by
  simp [copies,List.replicate_succ']

theorem copies_length (b : Digits) (k : ℕ) : (copies b k).length = k*b.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies_succ',List.length_append,ih,Nat.succ_mul]

theorem copies_value (b : Digits) (k : ℕ) :
    val (copies b k) = val b * ∑ i ∈ range k, (10^b.length)^i := by
  induction k with
  | zero => simp [copies,val]
  | succ k ih =>
    rw [copies_succ',val_append,ih,copies_length,sum_range_succ,mul_comm k,pow_mul]
    ring

theorem copies_quotient {b : Digits} (hb : b ≠ []) (k : ℕ) :
    val (copies b k) = val b * ((10^(k*b.length)-1)/(10^b.length-1)) := by
  have h : 2 ≤ 10^b.length :=
    Nat.le_trans (by decide : 2 ≤ 10^1)
      (Nat.pow_le_pow_right (by decide) (List.length_pos_iff.mpr hb))
  rw [copies_value,Nat.geomSum_eq h,← pow_mul,mul_comm b.length]

/-- Clearing the geometric denominator leaves an integer independent of k. -/
theorem fixed_divisor (a b : Digits) (k : ℕ) (h : good (a ++ copies b k)) :
    (2:ℤ)^(a.length+k*b.length) ∣
      (10^b.length-1)*(val a : ℤ) - 10^a.length*(val b : ℤ) := by
  have hd := h.2.1
  rw [List.length_append,copies_length,val_append,copies_value] at hd
  have hc : (2:ℤ)^(a.length+k*b.length) ∣
      val a + 10^a.length*((val b : ℤ) * ∑ i ∈ range k, ((10:ℤ)^b.length)^i) := by
    exact_mod_cast hd
  have hm := dvd_mul_of_dvd_right hc ((10:ℤ)^b.length-1)
  have he : (2:ℤ)^(a.length+k*b.length) ∣ 10^a.length*(val b : ℤ)*(10^b.length)^k := by
    rw [mul_right_comm,← pow_mul,← pow_add,mul_comm b.length]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _
  convert dvd_sub hm he using 1 <;> try rfl
  linear_combination -(10:ℤ)^a.length * (val b : ℤ) * geom_sum_mul ((10:ℤ)^b.length) k

theorem no_pumping {a b : Digits} (ha : a ≠ []) (hb : b ≠ []) :
    ¬ ∀ k, good (a ++ copies b k) := by
  intro h
  let B : ℤ := (10^b.length-1)*(val a : ℤ)-10^a.length*(val b : ℤ)
  have hw : ¬5 ∣ (val a : ℤ) := by
    have hg : good a := by simpa [copies] using h 0
    exact_mod_cast hg.2.2
  have hn : B ≠ 0 := by
    intro he
    have hv (l : Digits) (hl : l ≠ []) : (5:ℤ) ∣ 10^l.length :=
      (by decide : (5:ℤ) ∣ 10).trans (dvd_pow_self _ (List.length_pos_iff.mpr hl).ne')
    apply hw
    convert dvd_sub (dvd_mul_of_dvd_left (hv b hb) (val a : ℤ))
      (dvd_mul_of_dvd_left (hv a ha) (val b : ℤ)) using 1 <;> try rfl
    unfold B at he
    linarith
  have hle := Int.natAbs_le_of_dvd_ne_zero (fixed_divisor a b B.natAbs (h _)) hn
  rw [Int.natAbs_pow] at hle
  have hr : B.natAbs ≤ a.length+B.natAbs*b.length := le_trans
    (Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr hb)) (Nat.le_add_left _ _)
  exact (Nat.lt_pow_self (by decide : 1 < Int.natAbs 2) (n := B.natAbs)).not_ge
    ((Nat.pow_le_pow_right (by decide) hr).trans hle)

end EvenPowerDigits.Questions
