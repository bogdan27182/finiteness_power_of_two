module

public import CountingV3.BlockSplit

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable {q : ℝ}
variable (A : Alphabet) {i j s : ℕ}

def cond (e : ℕ) (n : ℤ) := e = 0 ∨ ¬(5:ℤ)^e ∣ n
def set (e s : ℕ) (c : ℤ) := (A.words s c).filter fun v => cond e (A.valAt s v)
def Q (e s : ℕ) (c : ℤ) (x : ℝ) (a : R5 s) :=
  ∑ v ∈ A.set e s c, A.W s v * Slope.phi s x (a*A.valAt s v)

theorem Q_nn (e s : ℕ) (c : ℤ) (x : ℝ) (a : R5 s) : 0 ≤ A.Q e s c x a :=
  sum_nonneg fun _ _ => mul_nonneg (A.W_nn ..) (pos ..)

theorem full (s : ℕ) (c : ℤ) (x : ℝ) (a : R5 s) : A.Q 0 s c x a = A.V s c x a 0 := by
  simp [Q,V,set,cond]

theorem Q_le (e s : ℕ) (c : ℤ) (x : ℝ) (a : R5 s) :
    A.Q e s c x a ≤ A.V s c x a 0 := by
  simp only [V,add_zero]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun v _ _ => mul_nonneg (A.W_nn ..) (pos ..))

theorem Q_split (hi : A.m ∣ i) (j : ℕ) (a : ℕ) (x : ℝ) (c : ℤ) {e : ℕ} (he : e ≤ i) :
    ∃ (T : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℝ) (b : ℕ × ℕ → ℤ) (y : ℕ × ℕ → ℝ),
      (∀ w ∈ T, 0 ≤ r w ∧ cond e (A.valAt i w.1)) ∧ (∑ w ∈ T, r w) = A.Q e i c x a ∧
      ∀ u : R5 j, j ≤ i ∨ u = 0 →
        A.Q e (i+j) c x (↑a+10^i*(u.val:R5 (i+j))) =
        ∑ w ∈ T, r w * A.V j (b w) (y w) a (u*A.valAt i w.1) := by
  obtain ⟨U,hU⟩ := A.words_split hi j c
  let L v := low i j a x (A.valAt i v)
  refine ⟨A.set e i c ×ˢ range (2^i),fun w => A.W i w.1 * weight i j w.2 (L w.1),
    fun w => U w.1,fun w => branch i j w.2 (L w.1),?_,?_,?_⟩
  · intro w hw
    exact ⟨mul_nonneg (A.W_nn ..) (CountingV3.weight_nonneg ..),(mem_filter.mp (mem_product.mp hw).1).2⟩
  · rw [sum_product,Q]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [L]
    rw [← mul_sum,CountingV3.weight_sum,low_eq]
  intro u hu
  rw [Q,set,sum_filter,hU,sum_product,set,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have h₀ (w : ℕ) : cond e (A.valAt (i+j) (v+A.count i*w)) ↔ cond e (A.valAt i v) := by
    have hd : (5:ℤ)^e ∣ (10:ℤ)^i*A.valAt j w := dvd_mul_of_dvd_left
      ((pow_dvd_pow _ he).trans (pow_dvd_pow_of_dvd (by decide : (5:ℤ) ∣ 10) _)) _
    rw [A.value hi j v w (mem_range.mp (mem_filter.mp hv).1),cond,cond,dvd_add_left hd]
  simp_rw [h₀]
  by_cases hx : cond e (A.valAt i v)
  · simp only [hx,if_true]
    exact A.break_word hi j a u hu x v (mem_range.mp (mem_filter.mp hv).1) _
  simp [hx]

variable {S : PairGrid.Class} {T H d : ℝ}

theorem V_top (h : A.Core S T H d q) (hs : A.m ∣ s)
    (a : ℕ) (ha : ¬5 ∣ a) (ht : (a:R5 8) ∈ S) (c : ℤ) (x : ℝ) (u : R5 s) :
    A.V s c x a u ≤ T^s := by
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing x c with
  | zero =>
    rw [V_shift]
    simp [V,words,count,W,muls,Slope.phi,liftAbs,digitProduct,
      show EvenPowerDigits.words 0 = {0} by decide +kernel]
  | succ n ih =>
    rw [V_shift]
    generalize x+u.val = y
    clear u
    rw [Nat.mul_succ,add_comm (A.m*n),← full]
    obtain ⟨F,r,b,z,hF,hr,he⟩ := A.Q_split dvd_rfl (A.m*n) a y c (Nat.zero_le _)
    have hh := he 0 (Or.inr rfl)
    simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero,zero_mul] at hh
    rw [hh,pow_add]
    have hg : good S (a:R5 A.m) := by
      have hm := A.hm
      rw [Slope.good,ZMod.val_natCast,Nat.dvd_mod_iff (dvd_pow_self _ A.mp.ne'),
        show (↑(a%5^A.m):R5 8) = a from (ZMod.natCast_eq_natCast_iff ..).mpr
          (Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hm))]
      exact ⟨ha,ht⟩
    have h₀ := A.first_V h c y hg
    rw [← full,← hr] at h₀
    have ht' : 0 ≤ T^(A.m*n) := (A.V_nn _ 0 0 a 0).trans (ih 0 0 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ ht')
    rw [sum_mul]
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (ih _ _ _) (hF w hw).1

end Alphabet

end
end CountingV3.Weighted
