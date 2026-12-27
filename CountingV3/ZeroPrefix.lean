module

public import CountingV3.BlockMoment

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

variable {S : PairGrid.Class} {T p : ℝ}

theorem zero_split (h : A.Scalars S T) (j : ℕ) (g : ℕ → ℝ) :
    (∑ v ∈ (A.words (A.m+j) 0).filter (fun v => (5:ℤ)^A.m ∣ A.valAt (A.m+j) v), g v) =
    ∑ v ∈ A.deleted, ∑ w ∈ A.words j 0, g (v+A.count A.m*w) := by
  have hp : 0 < A.count A.m := pow_pos A.hs _
  rw [words,filter_filter,sum_filter,A.count_split dvd_rfl,split_range _ _ hp,deleted,words,
    filter_filter,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hd (w : ℕ) : ((2:ℤ)^(A.m+j) ∣ A.valAt (A.m+j) (v+A.count A.m*w)-0 ∧
        (5:ℤ)^A.m ∣ A.valAt (A.m+j) (v+A.count A.m*w)) ↔
      ((2:ℤ)^A.m ∣ A.valAt A.m v-0 ∧ (5:ℤ)^A.m ∣ A.valAt A.m v) ∧
        (2:ℤ)^j ∣ A.valAt j w-0 := by
    have hz (u : ℤ) : (2:ℤ)^(A.m+j) ∣ (10:ℤ)^A.m*u ↔ (2:ℤ)^j ∣ u := by
      rw [pow_add,show (10:ℤ)=2*5 by decide,mul_pow, mul_assoc,mul_dvd_mul_iff_left (by positivity)]
      have hc : IsCoprime ((2:ℤ)^j) (5^A.m) :=
        ((show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow_left).pow_right
      exact ⟨fun h => hc.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩
    rw [A.value dvd_rfl j v w (mem_range.mp hv),sub_zero,sub_zero,sub_zero,
      dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : (5:ℤ) ∣ 10) _) _)]
    constructor
    · rintro ⟨h₂,h₅⟩
      have hh := (pow_dvd_pow (2:ℤ) (Nat.le_add_right A.m j)).trans h₂
      have ha := (dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 10) _) _)).mp hh
      have he := h.2.2.1 v (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by simpa using ha⟩,h₅⟩)
      rw [he,zero_add,hz] at h₂
      exact ⟨⟨ha,h₅⟩,h₂⟩
    · rintro ⟨⟨ha,h₅⟩,h₂⟩
      have he := h.2.2.1 v (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by simpa using ha⟩,h₅⟩)
      rw [he,zero_add,hz]
      exact ⟨h₂,dvd_zero _⟩
  simp_rw [hd]
  by_cases hh : (2:ℤ)^A.m ∣ A.valAt A.m v-0 ∧ (5:ℤ)^A.m ∣ A.valAt A.m v <;>
    simp only [hh,true_and,false_and,ite_true,ite_false,sum_const_zero,words,sum_filter]

def X (S : PairGrid.Class) (s : ℕ) (x : ℝ) (a : R5 s) :=
  if Slope.good S a then A.V s 0 x a 0 else 0

theorem X_nn (S : PairGrid.Class) (s : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ A.X S s x a := by
  unfold X; split; exact A.V_nn ..; exact le_rfl

theorem good_cast (hi : 8 ≤ i) (_hs : i ≤ s) (a : R5 s) :
    Slope.good S (a.val:R5 i) ↔ Slope.good S a := by
  rw [Slope.good,Slope.good,ZMod.val_natCast,Nat.dvd_mod_iff (dvd_pow_self _ (by omega : i ≠ 0)),
    show (↑(a.val%5^i):R5 8) = a.val from (ZMod.natCast_eq_natCast_iff ..).mpr
          (Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi))]

theorem X_eq (h : A.Scalars S T) (hj : 8 ≤ j) (x : ℝ) (a : R5 (A.m+j)) :
    A.X S (A.m+j) x a = A.Y S (A.m+j) x a +
      ∑ v ∈ A.deleted, ∑ n ∈ range (2^A.m), A.W A.m v * weight A.m j n x *
        A.X S j (branch A.m j n x) a.val := by
  have he := good_cast (S := S) hj (by omega) a
  by_cases ha : Slope.good S a
  · have hb := he.mpr ha
    simp only [X,Y,ha,hb,if_true]
    let f v := A.W (A.m+j) v * Slope.phi (A.m+j) x (a*A.valAt (A.m+j) v)
    have hh : A.V (A.m+j) 0 x a 0 = ∑ v ∈ A.words (A.m+j) 0, f v := by simp [V,f]
    rw [hh,← sum_filter_add_sum_filter_not _ (fun v => (5:ℤ)^A.m ∣ A.valAt (A.m+j) v),
      A.zero_split h,add_comm]
    congr 1
    · simp [Q,set,cond,A.mp.ne',f]
    refine sum_congr rfl fun v hv => ?_
    have h₀ := mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have hw := h.2.2.1 v hv
    have hu := A.break_word dvd_rfl j a.val 0 (Or.inr rfl) x v h₀ 0
    simpa only [f,hw,low,Int.cast_zero,mul_zero,Nat.cast_zero,ZMod.val_zero,add_zero,
      ZMod.natCast_zmod_val] using hu
  simp only [X,Y,he,ha,if_false,mul_zero,sum_const_zero,add_zero]

end Alphabet

end
end CountingV3.Weighted
