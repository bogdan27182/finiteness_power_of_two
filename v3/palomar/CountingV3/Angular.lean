module

public import CountingV3.Chord

@[expose] public section


/-! Interpolation on the angular grid. The two error constants are
finite sums over the nine coefficients of the ten digit weights. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical ComplexConjugate
set_option maxHeartbeats 2500000

def aNum : ℕ → ℂ
  | 1 => 6994 | 2 => -240 | 3 => -2587 | 4 => 22
  | 5 => 1733 | 6 => -44 | 7 => -1344 | 8 => 376 | _ => 0
def bNum : ℕ → ℂ
  | 1 => 24970 | 2 => -6588 | 3 => -7310 | 4 => 3780
  | 5 => 4206 | 6 => -2786 | 7 => -2810 | 8 => 2750 | _ => 0

def unitTerm (j : ℕ) : ℂ := if j = 0 then 1 else 0
def coef : ℕ → ℕ → ℂ
  | 0 | 8 => fun j => aNum j / 100000
  | 1 | 7 => fun j => bNum j / 100000
  | 2 | 6 => fun j => unitTerm j - bNum j / 100000
  | 3 | 5 => fun j => unitTerm j - aNum j / 100000
  | 4 => unitTerm
  | _ => fun _ => 0

theorem series_deform (z : ℂ) (d : ℕ) :
    deform z d = ∑ j ∈ range 9, coef d j * z^j := by
  by_cases hd : d < 10
  · interval_cases d <;> norm_num [sum_range_succ,coef,deform,unitTerm,aNum,bNum,A,B] <;> ring
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
    rw [add_comm]
    simp [coef,deform]

def g (y : ℝ) := deform (e y)
def G (y : ℝ) := asComplex (sq (g y))

theorem g_wave (d : ℕ) (y : ℝ) :
    g y d = ∑ j ∈ range 9, coef d j * e (j*y) := by
  rw [g,series_deform]
  simp_rw [mul_comm _ y,e_nat]

theorem G_wave (d : ℕ) (y : ℝ) :
    G y d = ∑ p ∈ range 9 ×ˢ range 9, (coef d p.1 * conj (coef d p.2)) *
      e (((p.1:ℝ)-p.2)*y) := by
  rw [G,asComplex,sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,g_wave,map_sum,
    sum_mul,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h (x : ℝ) : conj (e x) = e (-x) := by
    rw [e,e,← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
  rw [map_mul,h,sub_mul,sub_eq_add_neg,e_add]
  ring

def angularCost (d : ℕ) := ∑ j ∈ range 9, ‖coef d j‖ * (j:ℝ)^2
def squareCost (d : ℕ) :=
  ∑ p ∈ range 9 ×ˢ range 9, ‖coef d p.1 * conj (coef d p.2)‖ * ((p.1:ℝ)-p.2)^2

def Curvature (w : ℝ → ℕ → ℂ) (C : ℕ → ℝ) : Prop :=
  ∀ d a b t, t ∈ Set.Icc (0:ℝ) 1 →
    ‖w ((1-t)*a+t*b) d - blend t (w a d) (w b d)‖ ≤ C d * (5*(b-a)^2)

theorem g_curve : Curvature g angularCost := by
  intro d a b t ht
  simp only [g_wave]
  exact chord_sum _ (coef d) (fun j => j) a b ht

theorem G_curve : Curvature G squareCost := by
  intro d a b t ht
  simp only [G_wave]
  exact chord_sum _ (fun p : ℕ × ℕ => coef d p.1 * conj (coef d p.2))
    (fun p => (p.1:ℝ)-p.2) a b ht

theorem angular_chord {w : ℝ → ℕ → ℂ} {C : ℕ → ℝ} (hc : Curvature w C)
    (a b : ℝ) {τ t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : (∑ d ∈ range 10, C d) * (5*(b-a)^2) ≤ τ) (x : ℝ) :
    ‖symbol (w ((1-t)*a+t*b)) x‖ ≤
      (1-t)*‖symbol (w a) x‖ + t*‖symbol (w b) x‖ + τ := by
  have h : ‖symbol (w ((1-t)*a+t*b)) x - blend t (symbol (w a) x) (symbol (w b) x)‖ ≤ τ := by
    simp only [symbol,blend,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ he)
    rw [sum_mul]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_assoc,← mul_assoc (t:ℂ),← add_mul,← sub_mul,norm_mul,norm_e,mul_one]
    exact hc d a b t ht
  rw [norm_sub_rev] at h
  exact le_trans (norm_le_norm_add_norm_sub _ _) (add_le_add (norm_blend ht _ _) h)

end
end CountingV3.Disc
