import CountingV3.BlockGrid

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

def deleted :=
  (A.words A.m 0).filter fun w => (5:ℤ)^A.m ∣ A.valAt A.m w

def Core (S : PairGrid.Class) (T H d : ℝ) :=
  0 < H ∧ 0 < d ∧
  (∀ c : ZMod (2^A.m), A.massAt A.m c.val ≤ H^A.m) ∧
  (∃ M, Mesh A.m M (fun x => N 3.5 (A.psi A.m x)) (A.Lpsi A.m) (d^A.m)) ∧
  (∀ a : R5 A.m, good S a → ∀ c : ZMod (2^A.m), ∃ M,
    Mesh A.m M (fun x => A.V A.m c.val x a 0) (A.Lval A.m c.val) (T^A.m))

def Scalars (S : PairGrid.Class) (T : ℝ) :=
  A.Major ∧ A.Core S T 2.639205 1.808928 ∧
  (∀ w ∈ A.deleted, A.valAt A.m w = 0) ∧
  ∃ M B, 0 ≤ B ∧ Mesh A.m M (liftAbs A.m) (Slope.cost A.m / 10^A.m) B ∧
    (∑ w ∈ A.deleted, A.W A.m w) * B ≤ 1/2 * 4.17643^A.m

theorem words_eq (s : ℕ) (c : ℤ) :
    A.words s c = A.words s (c:ZMod (2^s)).val := by
  let z := (c:ZMod (2^s)).val
  have hd : (2:ℤ)^s ∣ (z:ℤ)-c := by
    have hh := (ZMod.intCast_eq_intCast_iff c (z:ℤ) (2^s)).mp
      (by rw [Int.cast_natCast,show z = _ from rfl,ZMod.natCast_zmod_val])
    simpa using hh.dvd
  ext v
  simp only [words,mem_filter]
  constructor
  · rintro ⟨hv,h⟩
    exact ⟨hv,by simpa [z] using dvd_sub h hd⟩
  · rintro ⟨hv,h⟩
    exact ⟨hv,by simpa [z] using dvd_add h hd⟩

variable {S : PairGrid.Class} {T H d : ℝ}

theorem first_V (h : A.Core S T H d) (c : ℤ) (x : ℝ) {a : R5 A.m} (ha : good S a) :
    A.V A.m c x a 0 ≤ T^A.m := by
  obtain ⟨M,hM⟩ := h.2.2.2.2 a ha (c:ZMod (2^A.m))
  rw [V,A.words_eq]
  exact A.V_mesh hM x

theorem mass_growth (h : A.Core S T H d) (hs : A.m ∣ s) (c : ℤ) :
    A.massAt s c ≤ (H:ℝ)^s := by
  have hH := h.1
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing c with
  | zero =>
    simp [massAt,words,count,W,muls]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm (A.m*n)]
    obtain ⟨U,hU⟩ := A.words_split dvd_rfl (A.m*n) c
    rw [massAt,hU,pow_add]
    have hm : A.massAt A.m c ≤ H^A.m := by
      rw [massAt,A.words_eq]
      exact h.2.2.1 _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [massAt,sum_mul]
    refine sum_le_sum fun v hv => ?_
    have h₀ := mem_range.mp (mem_filter.mp hv).1
    simp_rw [fun w => A.W_split dvd_rfl (A.m*n) v w h₀,← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _) (A.W_nn ..)

theorem psi_growth (h : A.Core S T H d) (hs : A.m ∣ s) (x : ℝ) :
    N 3.5 (A.psi s x) ≤ d^s := by
  obtain ⟨n,rfl⟩ := hs
  induction n generalizing x with
  | zero =>
    rw [mul_zero,pow_zero]
    have he : A.psi 0 x = fun _ => 1 := by
      ext
      simp [psi,lift,polyW,poly,count,W,muls,valAt,ix]
    rw [he,N_const (by norm_num) _ (by norm_num)]
  | succ n ih =>
    obtain ⟨M,hM⟩ := h.2.2.2.1
    have hd := h.2.1
    rw [Nat.mul_succ,add_comm (A.m*n),pow_add,mul_comm (d^A.m)]
    let B := (d:ℝ)^(A.m*n)
    have hb : 0 ≤ B := by unfold B; positivity
    refine (conditional (by norm_num : (0:ℝ) < 3.5) (A.psi_nn _ _) (g := fun a => B*A.psi A.m x a)
      (fun a => mul_nonneg hb (A.psi_nn ..)) ?_).trans ?_
    · intro a
      simp_rw [A.psi_join dvd_rfl (dvd_mul_right ..)]
      unfold psi
      rw [← A.weight_sum A.m (A.m*n)]
      exact pieces (by norm_num) _ _ (fun k => A.weight_nonneg ..)
        (fun k => A.psi (A.m*n) (branch A.m (A.m*n) k (x+a.val)))
        (fun _ _ => A.psi_nn ..) (fun _ _ => ih _)
    rw [N_mul (by norm_num) hb (A.psi_nn A.m x)]
    exact mul_le_mul_of_nonneg_left (A.psi_mesh hM x) hb

end Alphabet

end
end CountingV3.Weighted
