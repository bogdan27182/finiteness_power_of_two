module

public import CountingV3.LawSplit

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {P Q : Law} {i j N : ℕ}

def Model (P : Law) (i N : ℕ) :=
  ∀ x : ℝ, ∃ b : P.α → ℂ, (∀ a ∈ P.t, ‖b a‖ ≤ P.mass a) ∧
    ∀ u : ℕ, (↑‖digitProduct i (x+u/N)‖:ℂ) =
      ∑ a ∈ P.t, b a * e (-(P.val a:ℝ)*u/N)

theorem model_mul (hp : P.Model i N) (hq : Q.Model j N) :
    (P.times Q i).Model (i+j) N := by
  intro x
  obtain ⟨b,hb,he⟩ := hp x
  obtain ⟨c,hc,hf⟩ := hq (10^i*x)
  refine ⟨fun a => b a.1 * c a.2,fun a ha => ?_,fun u => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hb _ (mem_product.mp ha).1) (hc _ (mem_product.mp ha).2)
      (norm_nonneg _) (P.nn _)
  rw [product_split,norm_mul,Complex.ofReal_mul,he,
    show 10^i*(x+u/N) = 10^i*x+↑(10^i*u:ℕ)/N by push_cast; ring,hf,sum_mul]
  change _ = ∑ a ∈ P.t ×ˢ Q.t, b a.1 * c a.2 *
    e (-(↑(P.val a.1+10^i*Q.val a.2):ℝ)*u/N)
  rw [sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_mul_mul_comm,← e_add]
  push_cast
  congr 2
  ring

def one : Law := ⟨Unit,univ,fun _ => 0,fun _ => 1,fun _ => zero_le_one⟩

theorem model_one (N : ℕ) : one.Model 0 N := by
  intro x
  refine ⟨fun _ => 1,fun _ _ => by simp [one],fun u => ?_⟩
  simp [one,digitProduct,show words 0 = {0} by decide +kernel]

theorem total_one (c : ℤ) (z : R5 0) : one.total 0 c z ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => one.nn _)).trans ?_
  simp [one]

theorem ft_model (ξ : R5 j) (x : ℝ) :
    ft (phi j x) ξ =
      (∑ u ∈ range (10^j), (↑‖digitProduct j (x/10^j+u/(10^j:ℝ))‖:ℂ) *
        e (2^j*(ξ.val:ℝ)*u/10^j)) / 10^j := by
  rw [show (10:ℕ)^j = 5^j * 2^j by rw [← mul_pow]; norm_num,
    split_range _ _ (by positivity),ft,
    show (10:ℂ)^j = 2^j*5^j by rw [← mul_pow]; norm_num,← div_div,sum_div _ _ ((2:ℂ)^j)]
  congr 1
  refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ ?_
  · intro l hl
    exact ⟨l,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hl))⟩
  intro a _
  rw [Slope.phi,liftAbs,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_ofNat,div_mul_eq_mul_div,sum_mul,
    show a*ξ = ↑(a.val*ξ.val) by simp,char_nat,Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  push_cast
  rw [show 2^j*(ξ.val:ℝ)*(a.val+5^j*v)/10^j =
       a.val*(ξ.val:ℝ)/5^j + ↑(ξ.val*v:ℤ) by
         push_cast; rw [show (10:ℝ)=2*5 by norm_num,mul_pow]; field_simp,
    e_add,e_int,mul_one,← add_div,add_assoc]

theorem filter_law (ξ : R5 j) (z : ℤ) :
    (∑ u ∈ range (10^j), e (-(z:ℝ)*u/10^j) * e (2^j*(ξ.val:ℝ)*u/10^j)) =
      if target j z (2^j*ξ) then (10:ℂ)^j else 0 := by
  have ht : target j ((2:ℤ)^j*ξ.val) (2^j*ξ) :=
    ⟨dvd_mul_right ..,by simp⟩
  have ho := orthogonal (N := 10^j) (by positivity) ((2:ℤ)^j*ξ.val-z)
  have hx : (10:ℤ)^j ∣ 2^j*ξ.val-z ↔ target j z (2^j*ξ) := by
    rw [← dvd_neg,neg_sub,target_add _ _ _ ht]
  rw [dirichlet] at ho
  push_cast at ho
  simp only [hx] at ho
  rw [← ho]
  refine sum_congr rfl fun u _ => ?_
  rw [← e_add]
  congr 1
  ring

theorem alias_le (hp : P.Model j N) (hn : 10^j ∣ N) (ξ : R5 j) (hN : 0 < N) :
    supFT j ξ ≤ P.total j 0 (2^j*ξ) := by
  obtain ⟨k,rfl⟩ := hn
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hN)
  refine ciSup_le fun x => ?_
  obtain ⟨b,hb,he⟩ := hp (x/10^j)
  have he' (u : ℕ) : (↑‖digitProduct j (x/10^j+u/(10^j:ℝ))‖:ℂ) =
      ∑ a ∈ P.t, b a * e (-(P.val a:ℝ)*u/10^j) := by
    have hh := he (u*k)
    push_cast at hh
    simpa only [← mul_assoc,mul_div_mul_right _ _ (by positivity : (k:ℝ) ≠ 0)] using hh
  rw [ft_model]
  simp_rw [he',sum_mul,mul_assoc (b _)]
  rw [sum_comm]
  simp_rw [← mul_sum,filter_law]
  rw [sum_div,total,selected,sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
  rw [sub_zero]
  split <;> simp [hb v hv]

end
end CountingV3.Projected.Law
