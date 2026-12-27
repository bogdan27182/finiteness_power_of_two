module

public import CountingV3.Weighted

@[expose] public section


/-! Section 3, first arc. From a one-step majorant to every length. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def FirstTest (w : ℕ → ℂ) (β : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, 1/20 ≤ f x ∧ f x ≤ 5 ∧
    (∑ j ∈ range 10, ‖symbol w ((x+j)/10)‖ * f ((x+j)/10)) ≤ 10 * β * f x

def lattice (w : ℕ → ℂ) (s : ℕ) (x : ℝ) :=
  ∑ a ∈ range (10^s), ‖poly w s ((x+a)/10^s)‖

theorem lattice_succ (w : ℕ → ℂ) (s : ℕ) (x : ℝ) :
    lattice w (s+1) x =
      ∑ j ∈ range 10, ‖symbol w ((x+j)/10)‖ * lattice w s ((x+j)/10) := by
  rw [lattice,pow_succ' (10:ℕ),split_range _ _ (by decide)]
  refine sum_congr rfl fun j _ => ?_
  rw [lattice,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [poly_top,norm_mul]
  have h : (x+↑(j+10*n:ℕ))/10^(s+1) = ((x+j)/10+n)/10^s := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [h,mul_div_cancel₀ _ (by positivity)]
  have he (y : ℝ) : symbol w (y+n) = symbol w y := by
    refine sum_congr rfl fun d _ => ?_
    rw [add_mul,e_add,show (n:ℝ)*d = ↑((n:ℤ)*d) by push_cast; rfl,e_int,mul_one]
  rw [he]

theorem lattice_bound {w : ℕ → ℂ} {β : ℝ} {f : ℝ → ℝ} (hb : 0 < β) (h : FirstTest w β f)
    (s : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    lattice w s x ≤ (10*β)^s * 20 * f x := by
  induction s generalizing x with
  | zero =>
    simp [lattice,poly,coeff]
    linarith only [(h x hx).1]
  | succ s ih =>
    rw [lattice_succ]
    calc
      _ ≤ ∑ j ∈ range 10, (10*β)^s * 20 * (‖symbol w ((x+j)/10)‖ * f ((x+j)/10)) := by
        refine sum_le_sum fun j hj => ?_
        have hj' := mem_range.mp hj
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ ⟨by linarith [hx.1,Nat.cast_nonneg (α := ℝ) j],
          by have hh : (j:ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 by omega)
             linarith [hx.2]⟩) (norm_nonneg _)
      _ ≤ (10*β)^s * 20 * (10 * β * f x) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (h _ hx).2.2 (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem sample_L1 (w : ℕ → ℂ) (s : ℕ) (c : ℤ) :
    (2:ℝ)^s * (∑ i, ‖sample w s c i‖) ≤ lattice w s 0 := by
  rw [mul_sum,lattice,show (10:ℕ)^s = 5^s*2^s by rw [← mul_pow]; norm_num,
    split_range _ _ (by positivity)]
  let F := fun i : ℕ => ∑ v ∈ range (2^s), ‖poly w s ((0+↑(i+5^s*v:ℕ))/10^s)‖
  calc
    _ ≤ ∑ i : ZMod (5^s), F i.val := by
      refine sum_le_sum fun i _ => ?_
      have he := (congrArg norm (binary_filter w s c ((i.val:ℝ)/10^s))).le.trans (norm_sum_le _ _)
      simp only [norm_mul,norm_e,one_mul,norm_pow,Complex.norm_ofNat] at he
      refine he.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
      congr 2
      push_cast
      rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]
      field_simp
      ring
    _ = _ := by
      refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun _ _ => rfl)
      intro j hj
      exact ⟨j,mem_univ _,(ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩

theorem first_arc {w : ℕ → ℂ} {β : ℝ} {f : ℝ → ℝ} (hb : 0 < β) (h : FirstTest w β f)
    (s : ℕ) (c : ℤ) :
    (∑ i, ‖sample w s c i‖) ≤ 100 * 5^s * β^s := by
  have hx : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^s)
  refine ((sample_L1 w s c).trans (lattice_bound hb h s 0 hx)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h 0 hx).2.1 (by positivity : (0:ℝ) ≤ (10*β)^s*20)).trans ?_
  rw [show (10:ℝ) = 2*5 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end
end CountingV3.Disc
