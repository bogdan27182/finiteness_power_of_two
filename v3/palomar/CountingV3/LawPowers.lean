module

public import CountingV3.LawCover

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape Weighted
variable {N M R j h : ℕ} {P Q : Law} {D : ℝ}

theorem one_power (hp : P.Model 1 N) (ht : ∀ c z, P.total 1 c z ≤ 1.81)
    (hd : P.norm ≤ D) (n : ℕ) :
    ∃ Q : Law, Q.Model n N ∧ Q.norm ≤ D^n ∧ ∀ c z, Q.total n c z ≤ 1.81^n := by
  induction n with
  | zero =>
    exact ⟨one,model_one N,by simp [norm,one],fun c z => by simpa using total_one c z⟩
  | succ n ih =>
    obtain ⟨Q,hq,hQ,hh⟩ := ih
    rw [add_comm n 1]
    refine ⟨_,model_mul hp hq,?_,fun c z => ?_⟩
    · rw [norm_mul,pow_add,pow_one]
      exact mul_le_mul hd hQ Q.norm_nn (P.norm_nn.trans hd)
    have he := P.total_times Q c z (0:R5 n)
    simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,add_zero] at he
    rw [he,pow_add,pow_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht c (lo 1 z)) (by positivity))
    rw [total,sum_mul]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hh ..) (P.nn _)

def ofAlphabet (A : Alphabet) (t : ℕ) : Law :=
  ⟨ℕ,range (A.count t),A.valAt t,A.W t,A.W_nn t⟩

theorem model_block {A : Alphabet} (hp : (ofAlphabet A A.m).Model A.m N)
    (hj : A.m ∣ j) : (ofAlphabet A j).Model j N := by
  obtain ⟨u,rfl⟩ := hj
  induction u with
  | zero =>
    rw [mul_zero]
    intro x
    refine ⟨fun _ => 1,fun v _ => by simp [ofAlphabet,Alphabet.W,Alphabet.muls],fun v => ?_⟩
    simp [ofAlphabet,Alphabet.valAt,Alphabet.ix,Alphabet.count,digitProduct,
      show words 0 = {0} by decide +kernel]
  | succ u ih =>
    rw [Nat.mul_succ,add_comm]
    obtain h := model_mul hp ih
    intro x
    obtain ⟨b,hb,he⟩ := h x
    let r := A.count A.m
    have hr : 0 < r := pow_pos A.hs _
    refine ⟨fun v : ℕ => b (v%r,v/r),fun (v : ℕ) hv => ?_,fun v => ?_⟩
    · have h₀ : v%r < r := Nat.mod_lt v hr
      have h₁ : v/r < A.count (A.m*u) := by
        apply (Nat.div_lt_iff_lt_mul hr).mpr
        rw [mul_comm]
        have hl := mem_range.mp hv
        rwa [A.count_split dvd_rfl] at hl
      have hh := hb (v%r,v/r) (mem_product.mpr ⟨mem_range.mpr h₀,mem_range.mpr h₁⟩)
      change _ ≤ A.W _ v
      convert hh using 1
      exact (congrArg (A.W (A.m+A.m*u)) (Nat.mod_add_div v r)).symm.trans
        (A.W_split dvd_rfl _ _ _ h₀)
    rw [he]
    change (∑ p ∈ range r ×ˢ range (A.count (A.m*u)), b p *
      e (-(↑(A.valAt A.m p.1 + 10^A.m*A.valAt (A.m*u) p.2):ℝ)*v/N)) =
      ∑ w ∈ range (A.count (A.m+A.m*u)), b (w%r,w/r) *
        e (-(A.valAt (A.m+A.m*u) w:ℝ)*v/N)
    rw [sum_product,A.count_split dvd_rfl,split_range _ _ hr]
    refine sum_congr rfl fun a ha => sum_congr rfl fun w _ => ?_
    have ha' := mem_range.mp ha
    rw [A.value dvd_rfl _ _ _ ha',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha',
      Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt ha',zero_add]
    rfl

end
end CountingV3.Projected.Law
