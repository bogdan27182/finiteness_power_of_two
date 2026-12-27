import EvenPowerDigits.Attained
import EvenPowerDigits.Dimension.Decimal
import EvenPowerDigits.Dimension.Biased

/-! Continuations of an admissible ending (Section 9).
The reduced rational and its image in the 2-adic integers are both
specified. A continuation always starts above the given low digits. -/

namespace EvenPowerDigits.Questions

open Finset

variable {j r k W Y Z : ℕ}

theorem split_words (j r W : ℕ) :
    W ∈ words (j+r) ↔ W % 10^j ∈ words j ∧ W / 10^j ∈ words r := by
  simpa [Dim.language,words,digit] using
    Dim.language_split (by decide : 0 < 10) (range 5) j r W

theorem word_lt (hw : W ∈ words j) : W < 10^j := mem_range.mp (mem_filter.mp hw).1

theorem join_words (hw : W ∈ words j) (hy : Y ∈ words r) :
    W + 10^j*Y ∈ words (j+r) := by
  rw [split_words,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word_lt hw),
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (word_lt hw),zero_add]
  exact ⟨hw,hy⟩

theorem extend_iff (hj : 0 < j) (hw : admissibleEnd j W) (hy : Y ∈ words r) :
    admissibleEnd (j+r) (W+10^j*Y) ↔ 2^(j+r) ∣ W+10^j*Y := by
  refine ⟨fun h => h.2.1,fun h => ⟨join_words hw.1 hy,h,?_⟩⟩
  have hd : 5 ∣ 10^j*Y := dvd_mul_of_dvd_left
    ((by decide : 5 ∣ 10).trans (dvd_pow_self _ hj.ne')) _
  exact fun hc => hw.2.2 ((Nat.dvd_add_iff_left hd).mpr hc)

noncomputable def target (j W : ℕ) : ℤ_[2] :=
  -((W/2^j:ℕ) : ℤ_[2]) * ((5:ℤ_[2])^j).inv

theorem norm_five (j : ℕ) : ‖(5:ℤ_[2])^j‖ = 1 := by
  have h := (PadicInt.norm_natCast_eq_one_iff (p := 2)).mpr
    ((by decide : Nat.Coprime 2 5).pow_right j)
  simpa using h

theorem target_eq (j W : ℕ) :
    (5:ℤ_[2])^j * target j W = -((W/2^j:ℕ) : ℤ_[2]) := by
  rw [target,mul_left_comm,PadicInt.mul_inv (norm_five j),mul_one]

theorem times_ten (hw : admissibleEnd j W) : (10:ℤ_[2])^j * target j W = -W := by
  have ht := Nat.mul_div_cancel' hw.2.1
  rw [show (10:ℤ_[2]) = 2*5 by norm_num,mul_pow,mul_assoc,target_eq,mul_neg]
  exact congrArg Neg.neg (by exact_mod_cast ht : (2:ℤ_[2])^j * (W/2^j:ℕ) = W)

theorem target_rat (hw : admissibleEnd j W) :
    (target j W : ℚ_[2]) = ((-(W : ℚ)/10^j : ℚ) : ℚ_[2]) := by
  have h := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) (times_ten hw)
  push_cast at h ⊢
  rw [eq_div_iff (pow_ne_zero _ (by norm_num)),mul_comm]
  exact h

theorem target_den (hw : admissibleEnd j W) : (-(W : ℚ)/10^j).den = 5^j := by
  let t := W/2^j
  have he : 2^j * t = W := Nat.mul_div_cancel' hw.2.1
  have hu : ¬5 ∣ t := fun ht => hw.2.2 (he ▸ dvd_mul_of_dvd_right ht _)
  have hc : Nat.Coprime t (5^j) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hu).symm.pow_right j
  have hq : (-(W : ℚ)/10^j) = ((-(t:ℤ) : ℤ) : ℚ) / (((5^j:ℕ):ℤ):ℚ) := by
    rw [← he,show (10:ℚ) = 2*5 by norm_num,mul_pow]
    push_cast
    field_simp
  rw [hq]
  have h := Rat.den_div_eq_of_coprime (a := -(t:ℤ)) (b := ((5^j:ℕ):ℤ))
    (by positivity) (by simpa using hc)
  exact_mod_cast h

theorem target_injective (hw : admissibleEnd j W) (hz : admissibleEnd k Z)
    (ht : target j W = target k Z) : j = k ∧ W = Z := by
  have he : -(W:ℚ)/10^j = -(Z:ℚ)/10^k := by
    apply Rat.cast_injective (α := ℚ_[2])
    rw [← target_rat hw,← target_rat hz,ht]
  have hj : j = k := Nat.pow_right_injective (by decide : 2 ≤ 5)
    (by dsimp only; rw [← target_den hw,← target_den hz,he])
  subst k
  exact ⟨rfl,by exact_mod_cast neg_injective ((div_left_inj' (by positivity)).mp he)⟩

theorem continuation (hw : admissibleEnd j W) (Y r : ℕ) :
    2^(j+r) ∣ W+10^j*Y ↔
      (Y : ZMod (2^r)) = PadicInt.toZModPow r (target j W) := by
  have hc : 2^(j+r) ∣ W+10^j*Y ↔ 2^r ∣ (W/2^j + 5^j*Y) := by
    rw [pow_add,show (10:ℕ) = 2*5 by decide,mul_pow,mul_assoc]
    conv_lhs => rhs; lhs; rw [← Nat.mul_div_cancel' hw.2.1]
    rw [← mul_add,mul_dvd_mul_iff_left (by positivity)]
  have he := congrArg (PadicInt.toZModPow r) (target_eq j W)
  rw [map_mul,map_neg,map_natCast] at he
  rw [hc,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    add_comm,← eq_neg_iff_add_eq_zero]
  have hu := (PadicInt.isUnit_iff.mpr (norm_five j)).map (PadicInt.toZModPow r)
  rw [← he,map_pow,map_ofNat]
  rw [map_pow,map_ofNat] at hu
  exact hu.mul_right_inj

/-- Decimal words having only the digits zero and one represent all
classes modulo 2^r, with no repetitions. -/
theorem binary_residue (r : ℕ) (u : ZMod (2^r)) :
    ∃ Y ∈ words r, (∀ i < r, digit Y i < 2) ∧ (Y : ZMod (2^r)) = u := by
  let S := Dim.decimal (range 2) (range_mono (by decide)) (by simp)
  have hi : Set.InjOn (fun Y : ℕ => (Y : ZMod (2^r))) ↑(S.words r) := by
    have := S.words_inj (by exact subset_rfl) r
    rw [show S.e = 1 from rfl,one_mul] at this
    exact this
  have hc : (S.words r).card = 2^r := by
    rw [S.words_card,show S.D = range 2 from rfl,card_range]
  have ha : (S.words r).image (fun Y : ℕ => (Y : ZMod (2^r))) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hi,hc,ZMod.card]
  obtain ⟨Y,hy,hu⟩ := mem_image.mp (ha.symm ▸ mem_univ u :
    u ∈ (S.words r).image (fun Y : ℕ => (Y : ZMod (2^r))))
  change Y ∈ Dim.language 10 (range 2) r at hy
  simp only [Dim.language,mem_filter,mem_range] at hy
  refine ⟨Y,mem_filter.mpr ⟨mem_range.mpr hy.1,fun i hi =>
    lt_trans (hy.2 i (mem_range.mp hi)) (by decide)⟩,hy.2,hu⟩

theorem distinct_continuations (hj : 0 < j) (hk : 0 < k)
    (hw : admissibleEnd j W) (hz : admissibleEnd k Z) (hne : j ≠ k ∨ W ≠ Z) :
    ∃ r : ℕ, 0 < r ∧ ∃ Y ∈ words r, (∀ i < r, digit Y i < 2) ∧
      admissibleEnd (j+r) (W+10^j*Y) ∧ ¬ admissibleEnd (k+r) (Z+10^k*Y) := by
  have ht : target j W ≠ target k Z := fun he => by
    obtain ⟨h₁,h₂⟩ := target_injective hw hz he
    exact hne.elim (fun h => h h₁) (fun h => h h₂)
  rw [Ne,← PadicInt.ext_of_toZModPow] at ht
  push Not at ht
  obtain ⟨r,hr⟩ := ht
  have hr' : 0 < r := by
    cases r with
    | zero =>
      have : Subsingleton (ZMod (2^0)) := by rw [pow_zero]; infer_instance
      exact False.elim (hr (Subsingleton.elim _ _))
    | succ r => omega
  obtain ⟨Y,hy,hb,he⟩ := binary_residue r (PadicInt.toZModPow r (target j W))
  refine ⟨r,hr',Y,hy,hb,?_⟩
  rw [extend_iff hj hw hy,extend_iff hk hz hy,continuation hw,continuation hz,he]
  exact ⟨rfl,hr⟩

end EvenPowerDigits.Questions
