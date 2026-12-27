module

public import CountingV3.LayerSum

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n i r h R : ℕ} (S : Shape n)

inductive Regular (R : ℕ) : ∀ {h : ℕ}, (R5 h → ℝ) → Prop where
  | last (F : R5 0 → ℝ) (hf : ∀ z, 0 ≤ F z) (hl : ∀ z, F z ≤ 1) : Regular R F
  | step {h : ℕ} (F : R5 (R+h) → ℝ) (M : R5 R → ℝ)
      (hf : ∀ z, 0 ≤ F z) (hm : ∀ z, 0 ≤ M z) (ht : Test M)
      (P : (R5 h → ℝ) → Prop) (hl : Layer F M P) (he : ∀ G, P G → Regular R G) : Regular R F

theorem next_dvd (hi : R ≤ i) (v b a : R5 n) :
    (5:R5 n)^R ∣ (S.next (10^i) v b a).t := by
  apply dvd_mul_of_dvd_right
  rw [show (10:R5 n) = 5*2 by norm_num,mul_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _

theorem cut_zero (hi : i ≤ n) (ht : (5:R5 n)^i ∣ S.t) : cut hi S.t = 0 := by
  obtain ⟨z,hz⟩ := ht
  rw [hz,map_mul,map_pow,map_ofNat,show (5:R5 i)^i = 0 by
    exact_mod_cast ZMod.natCast_self (5^i),zero_mul]

theorem regular (hn : 0 < n) (hv : S.valid) (hr : r ≤ n) (hh : h ≤ r)
    (ht : h = 0 ∨ (5:R5 n)^R ∣ S.t)
    {F : R5 h → ℝ} (hf : Regular R F) (c : ℤ) (x y : ℝ) :
    Expands (S.value r h c F x y) 1 := by
  induction hf generalizing S r c x y with
  | last F hf hl => exact S.last hn hv hr hf hl c x y
  | @step h F M hf hm hm' P hl he ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show R ≤ r by omega)
    have h₀ : R ≤ n := by omega
    have hz : cut h₀ S.t = 0 := by
      rcases ht with e|e
      · have : R = 0 := by omega
        subst R
        exact S.cut_zero h₀ (by simp)
      exact S.cut_zero h₀ e
    obtain ⟨t,ht⟩ := S.row hn hv h₀ hz c hm hm' x y
    refine Expands.step _ t 1 zero_le_one fun a b => ?_
    rw [one_mul]
    refine S.layer_step hn hv hr (by omega) hf hm hl c x y a b ?_ (ht a b)
    intro v G hG c' x' y'
    exact ih G hG _ (S.next_valid hn hv ..) (by omega) (by omega)
      (Or.inr (S.next_dvd le_rfl ..)) c' x' y'

inductive Initial (R : ℕ) (B : ℝ) : ∀ {j : ℕ}, (R5 j → ℝ) → Prop where
  | start {i h : ℕ} (F : R5 (i+h) → ℝ) (M : R5 i → ℝ)
      (hi : i ≤ 2*R) (hh : h = 0 ∨ R ≤ i) (hf : ∀ z, 0 ≤ F z)
      (hm : ∀ z, 0 ≤ M z) (ht : ∀ z, M z ≤ B)
      (hl : Layer F M (fun G => Regular R G)) : Initial R B F

def overhead (R : ℕ) (B : ℝ) := B*45^(2*R)*√((5:ℝ)^(2*R))

theorem initial {B : ℝ} (hb : 1 ≤ B) (hn : 0 < n) (hv : S.valid)
    (hr : r ≤ n) (hh : h ≤ r) {F : R5 h → ℝ} (hf : Initial R B F) (c : ℤ) (x y : ℝ) :
    Expands (S.value r h c F x y) (overhead R B) := by
  cases hf with
  | @start i h F M hi hh' hf hm ht hl =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ r by omega)
    have := zero_lt_one.trans_le hb
    refine enlarge (S.value_nn hf c x y)
      (show 0 ≤ B * 45^i * √((5:ℝ)^i) by positivity)
      (Expands.initial _ _ (by positivity) ?_) ?_
    · intro a b
      refine S.layer_step hn hv hr (by omega) hf hm hl c x y a b ?_ (S.short hb hm ht ..)
      intro v G hG c' x' y'
      exact regular _ hn (S.next_valid hn hv ..) (by omega) (by omega)
        (hh'.imp_right fun h => S.next_dvd h ..) hG c' x' y'
    · unfold overhead
      gcongr <;> norm_num

end
end CountingV3.Projected.Shape
