module

public import CountingV3.Lift
public import CountingV3.Parseval

@[expose] public section


/-! Digit weights on the ten decimal symbols. A translated alphabet
0,...,8 is used for the analytic deformation. Leading zeroes contribute
their weight. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1300000

def coeff {A : Type} [Monoid A] (w : ℕ → A) : ℕ → ℕ → A
  | 0, _ => 1
  | s+1, n => w (n%10) * coeff w s (n/10)

theorem coeff_low {A : Type} [Monoid A] (w : ℕ → A) {d : ℕ} (hd : d < 10) (s n : ℕ) :
    coeff w (s+1) (d+10*n) = w d * coeff w s n := by
  obtain ⟨hu,hl⟩ := (Nat.div_mod_unique (by decide : 0 < 10)).mpr
    (show d+10*n = d+10*n ∧ d < 10 from ⟨rfl,hd⟩)
  rw [coeff,hu,hl]

def box (s : ℕ) (c : ℤ) := (range (10^s)).filter fun n : ℕ => (2:ℤ)^s ∣ (n:ℤ)-c

theorem mem_box {s n : ℕ} {c : ℤ} :
    n ∈ box s c ↔ n < 10^s ∧ (2:ℤ)^s ∣ (n:ℤ)-c := by
  rw [box,mem_filter,mem_range]

def mass (w : ℕ → ℝ) (s : ℕ) (c : ℤ) := ∑ n ∈ box s c, coeff w s n

def poly (w : ℕ → ℂ) (s : ℕ) (y : ℝ) :=
  ∑ n ∈ range (10^s), coeff w s n * e (y*n)

def symbol (w : ℕ → ℂ) (y : ℝ) := ∑ d ∈ range 10, w d * e (y*d)

def restricted (w : ℕ → ℂ) (s : ℕ) (c : ℤ) (y : ℝ) :=
  ∑ n ∈ box s c, coeff w s n * e (y*n)

def sample (w : ℕ → ℂ) (s : ℕ) (c : ℤ) (i : ZMod (5^s)) :=
  restricted w s c (i.val / (10:ℝ)^s)

theorem poly_succ (w : ℕ → ℂ) (s : ℕ) (y : ℝ) :
    poly w (s+1) y = symbol w y * poly w s (10*y) := by
  rw [poly,pow_succ',split_range _ _ (by decide),symbol,poly,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_low _ (mem_range.mp hd)]
  push_cast
  rw [show y*(d+10*n) = y*d+10*y*n by ring,e_add]
  ring

theorem poly_period (w : ℕ → ℂ) (s : ℕ) (y : ℝ) (k : ℕ) :
    poly w s (y+k) = poly w s y := by
  refine sum_congr rfl fun n _ => ?_
  rw [add_mul,e_add,show (k:ℝ)*n = ↑((k:ℤ)*n) by push_cast; rfl,e_int,mul_one]

theorem poly_top (w : ℕ → ℂ) (s : ℕ) (y : ℝ) :
    poly w (s+1) y = symbol w (10^s*y) * poly w s y := by
  induction s generalizing y with
  | zero => rw [poly_succ]; simp [poly,coeff]
  | succ s ih =>
    rw [poly_succ w (s+1),ih,poly_succ w s,pow_succ,mul_assoc (10^s:ℝ)]
    ring

theorem binary_filter (w : ℕ → ℂ) (s : ℕ) (c : ℤ) (y : ℝ) :
    (2:ℂ)^s * restricted w s c y =
      ∑ v ∈ range (2^s), e (-(c:ℝ)*v/2^s) * poly w s (y + v/2^s) := by
  simp only [restricted,box,sum_filter,poly,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have h := orthogonal (N := 2^s) (by positivity) ((n:ℤ)-c)
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at h
  calc
    _ = coeff w s n * e (y*n) * dirichlet (2^s) (((n:ℤ)-c:ℤ)/((2:ℝ)^s)) := by
      rw [h]; split <;> simp [mul_comm]
    _ = _ := by
      rw [dirichlet,mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_assoc,← e_add,mul_left_comm (e _),← e_add]
      push_cast
      congr 2
      ring

def sq (w : ℕ → ℂ) (d : ℕ) := ‖w d‖^2

theorem sq_coeff (w : ℕ → ℂ) (s n : ℕ) : ‖coeff w s n‖^2 = coeff (sq w) s n := by
  induction s generalizing n with
  | zero => simp [coeff]
  | succ s ih => rw [coeff,coeff,norm_mul,mul_pow,ih]; rfl

theorem weighted_parseval (w : ℕ → ℂ) (s : ℕ) (c : ℤ) :
    (∑ i, ‖sample w s c i‖ ^ 2) = (5:ℝ)^s * mass (sq w) s c := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,mass,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_ofNat,mul_sum]
  simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,sample,restricted,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  have pair (m : ℕ) (hm : m ∈ box s c) :
      (∑ i : ZMod (5^s), coeff w s n * e (i.val / (10:ℝ)^s * n) *
        conj (coeff w s m * e (i.val / (10:ℝ)^s * m))) =
      (coeff w s n * conj (coeff w s m)) * (if n = m then (5:ℂ)^s else 0) := by
    rw [← orthogonal_range (mem_box.mp hn) (mem_box.mp hm),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
    ring
  refine (sum_eq_single_of_mem n hn (fun m hm hne => ?_)).trans ?_
  · rw [pair m hm,if_neg hne.symm,mul_zero]
  · rw [pair n hn,if_pos rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq,sq_coeff,mul_comm]

end
end CountingV3.Disc
