import CountingV3.Ordinary

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Arbitrary finite systems of signed frequencies. The digits of an
index encode the choices of frequencies. Different choices are kept
separate even when they represent the same integer. -/
structure Alphabet where
  m : ℕ
  hm : 8 ≤ m
  size : ℕ
  hs : 0 < size
  val : Fin size → ℤ
  coef : Fin size → ℂ
  mass : Fin size → ℝ
  dominates : ∀ i, ‖coef i‖ ≤ mass i

namespace Alphabet

variable (A : Alphabet)
def digit (v : ℕ) : Fin A.size := ⟨v%A.size,Nat.mod_lt _ A.hs⟩
def count (s : ℕ) := A.size^(s/A.m)
def ix : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, v => A.val (A.digit v) + 10^A.m * ix n (v/A.size)

def muls {R : Type} [Monoid R] (f : Fin A.size → R) : ℕ → ℕ → R
  | 0, _ => 1
  | n+1, v => f (A.digit v) * muls f n (v/A.size)

def valAt (s : ℕ) := A.ix (s/A.m)
def W (s : ℕ) := A.muls A.mass (s/A.m)
def C (s : ℕ) := A.muls A.coef (s/A.m)

theorem mp : 0 < A.m := lt_of_lt_of_le (by decide) A.hm

theorem norm_C (s v : ℕ) : ‖A.C s v‖ ≤ A.W s v := by
  unfold C W
  generalize s/A.m = n
  induction n generalizing v with
  | zero => simp [muls]
  | succ n ih =>
    rw [muls,muls,norm_mul]
    exact mul_le_mul (A.dominates _) (ih _) (norm_nonneg _) ((norm_nonneg _).trans (A.dominates _))

theorem W_nn (s v : ℕ) : 0 ≤ A.W s v := (norm_nonneg _).trans (A.norm_C s v)

variable {i j : ℕ}

theorem count_split (hi : A.m ∣ i) (j : ℕ) : A.count (i+j) = A.count i * A.count j := by
  rw [count,count,count,Nat.add_div_of_dvd_right hi,pow_add]

theorem ix_split (i j v w : ℕ) (hv : v < A.size^i) :
    A.ix (i+j) (v+A.size^i*w) = A.ix i v + 10^(A.m*i)*A.ix j w := by
  induction i generalizing v with
  | zero => simp only [pow_zero] at hv; simp [show v=0 by omega,ix]
  | succ i ih =>
    have he : A.digit (v+A.size^(i+1)*w) = A.digit v := by
      apply Fin.ext
      simp only [digit,pow_succ',mul_assoc,Nat.add_mul_mod_self_left]
    have hh : v/A.size < A.size^i := (Nat.div_lt_iff_lt_mul A.hs).mpr (by rwa [← pow_succ])
    rw [Nat.succ_add,ix,ix,he,pow_succ' A.size,mul_assoc A.size,
      Nat.add_mul_div_left _ _ A.hs,ih _ hh,Nat.mul_succ,pow_add]
    ring

theorem muls_split {R : Type} [Monoid R] (f : Fin A.size → R) (i j v w : ℕ) (hv : v < A.size^i) :
    A.muls f (i+j) (v+A.size^i*w) = A.muls f i v * A.muls f j w := by
  induction i generalizing v with
  | zero => simp only [pow_zero] at hv; simp [show v=0 by omega,muls]
  | succ i ih =>
    have he : A.digit (v+A.size^(i+1)*w) = A.digit v := by
      apply Fin.ext
      simp only [digit,pow_succ',mul_assoc,Nat.add_mul_mod_self_left]
    have hh : v/A.size < A.size^i := (Nat.div_lt_iff_lt_mul A.hs).mpr (by rwa [← pow_succ])
    rw [Nat.succ_add,muls,muls,he,pow_succ' A.size,mul_assoc A.size,
      Nat.add_mul_div_left _ _ A.hs,ih _ hh,mul_assoc]

theorem value (hi : A.m ∣ i) (j v w : ℕ) (hv : v < A.count i) :
    A.valAt (i+j) (v+A.count i*w) = A.valAt i v + 10^i*A.valAt j w := by
  rw [valAt,count,Nat.add_div_of_dvd_right hi,ix_split _ _ _ _ _ hv,Nat.mul_div_cancel' hi]; rfl

theorem W_split (hi : A.m ∣ i) (j v w : ℕ) (hv : v < A.count i) :
    A.W (i+j) (v+A.count i*w) = A.W i v * A.W j w := by
  rw [W,count,Nat.add_div_of_dvd_right hi,muls_split _ _ _ _ _ _ hv]; rfl

theorem C_split (hi : A.m ∣ i) (j v w : ℕ) (hv : v < A.count i) :
    A.C (i+j) (v+A.count i*w) = A.C i v * A.C j w := by
  rw [C,count,Nat.add_div_of_dvd_right hi,muls_split _ _ _ _ _ _ hv]; rfl

def words (s : ℕ) (c : ℤ) := (range (A.count s)).filter fun v => (2:ℤ)^s ∣ A.valAt s v - c

theorem valid (i j : ℕ) (c : ℤ) : ∃ U : ℕ → ℤ, ∀ v w : ℕ,
    (2:ℤ)^(i+j) ∣ A.valAt i v + 10^i*A.valAt j w-c ↔
      (2:ℤ)^i ∣ A.valAt i v-c ∧ (2:ℤ)^j ∣ A.valAt j w-U v := by
  have hc : IsCoprime ((2:ℤ)^j) (5^i) :=
    ((show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow_left).pow_right
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨fun v => -b*((A.valAt i v-c)/2^i),fun v w => ?_⟩
  dsimp only
  rw [add_sub_right_comm,show (10:ℤ) = 2*5 by decide,mul_pow,pow_add]
  by_cases hx : (2:ℤ)^i ∣ A.valAt i v-c
  · rw [and_iff_right hx]
    obtain ⟨z,hz⟩ := hx
    rw [hz,Int.mul_ediv_cancel_left _ (by positivity),mul_assoc ((2:ℤ)^i),
      ← mul_add,mul_dvd_mul_iff_left (by positivity)]
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨b*u + a*A.valAt j w,?_⟩
      linear_combination b*hu - A.valAt j w*hab
    · rintro ⟨u,hu⟩
      refine ⟨5^i*u+a*z,?_⟩
      linear_combination (5:ℤ)^i*hu-z*hab
  · rw [iff_false_intro hx,false_and,iff_false]
    exact fun h => hx ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _)).mp
      ((dvd_mul_right ..).trans h))

theorem words_split (hi : A.m ∣ i) (j : ℕ) (c : ℤ) :
    ∃ U : ℕ → ℤ, ∀ f : ℕ → ℝ, ∑ v ∈ A.words (i+j) c, f v =
      ∑ v ∈ A.words i c, ∑ w ∈ A.words j (U v), f (v+A.count i*w) := by
  obtain ⟨U,hU⟩ := A.valid i j c
  refine ⟨U,fun f => ?_⟩
  have hp : 0 < A.count i := pow_pos A.hs (i/A.m)
  rw [words,sum_filter,A.count_split hi,split_range _ _ hp,words,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  simp_rw [fun w => A.value hi j v w (mem_range.mp hv),hU]
  by_cases hx : (2:ℤ)^i ∣ A.valAt i v - c <;> simp [hx,words,sum_filter]

end Alphabet

end
end CountingV3.Weighted
