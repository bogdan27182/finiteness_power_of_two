module

public import CountingV3.KernelBand
public import CountingV3.SharedFrequency

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j s : ℕ}

def err (s k J C : ℕ) (x : ℝ) (θ : R5 s) :=
  ∑ W ∈ lowerWords s J, (K k (quad C W θ) - 1) * Completion.linear x W θ

def inverse (s C : ℕ) := ((C:R5 s)⁻¹).val

theorem err_eq (k J C : ℕ) (x : ℝ) (θ : R5 s) (hθ : IsUnit θ) :
    (err s k J C x θ : ℂ) = ∑ m ∈ band k,
      (coef k m:ℂ)*mode s J (-m*inverse s C) (-x) θ := by
  simp only [err,Complex.ofReal_sum,Complex.ofReal_mul,band_eq,sum_mul,mode,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun W _ => ?_
  have he : Completion.linear x W θ = phi s (-x) (θ*W) := by
    rw [Completion.linear,if_pos hθ,← phi_neg,neg_mul]
    rfl
  rw [he,term,mul_assoc]
  have hh : quad C W θ * (m:R5 s) = θ*(W:R5 s)^2*↑(-m*inverse s C) := by
    unfold quad inverse
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hh]

theorem join_unit (hi : 0 < i) (a : R5 i) (u : R5 j) :
    IsUnit (join a u) ↔ ¬ 5 ∣ a.val := by
  have hh : 5 ∣ (join a u).val ↔ 5 ∣ a.val := by
    have he := congrArg ZMod.val (down_join a u)
    rw [down,ZMod.val_natCast] at he
    rw [← he,Nat.dvd_mod_iff (dvd_pow_self _ hi.ne')]
  exact ⟨fun h h' => val_unit (by omega) h (hh.mpr h'),fun h => by
    simpa using unit_nat (i+j) (mt hh.mp h)⟩

def shared (k J B : ℕ) (x : ℝ) (a : R5 i) (ξ : R5 j) :=
  if ¬5 ∣ a.val then
    ∑ m ∈ band k, ∑ p ∈ lowerWords i J, productTerm a ξ (-m*B) x p
  else 0

theorem twist_bound (hi : 0 < i) (h : j ≤ i) (k J C : ℕ) (x : ℝ) (a : R5 i) (ξ : R5 j) :
    ‖ft (fun u : R5 j => err (i+j) k J C x (join a u)) ξ‖ ≤
      shared k J (inverse (i+j) C) (-x) a ξ := by
  rw [shared]
  split
  · rename_i ha
    change ‖fourier (fun u : R5 j => (err (i+j) k J C x (join a u):ℂ)) ξ‖ ≤ _
    simp_rw [fun u => err_eq k J C x (join a u) ((join_unit hi a u).mpr ha)]
    rw [fourier_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [fourier_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coef_range k m).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coef_range k m).2).trans
      (mode_bound hi h _ _ _ _ _)
  rename_i ha
  simp [ft,err,Completion.linear,join_unit hi,ha]

def total (i j k J B : ℕ) (x : ℝ) :=
  av (fun a : R5 i => ∑ ξ ∈ univ.filter (fun ξ : R5 j => 5^k ∣ ξ.val),
    (shared k J B x a ξ)^2)

theorem shared_bound (hi : 0 < i) (h : j ≤ i) {k : ℕ} (hk : k ≤ j) (J C : ℕ) (x : ℝ) :
    av (fun θ => (P k (err (i+j) k J C x) θ)^2) ≤ total i j k J (inverse (i+j) C) (-x) := by
  rw [project_parseval hk]
  exact av_mono fun a => sum_le_sum fun ξ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (twist_bound hi h k J C x a ξ) 2

end
end CountingV3.Projected
