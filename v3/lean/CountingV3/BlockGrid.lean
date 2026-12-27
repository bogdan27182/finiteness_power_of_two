import CountingV3.BlockLift

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
theorem lift_lip (s : ℕ) (x y : ℝ) :
    |A.lift s x-A.lift s y| ≤ A.costW s (fun v => ↑(A.W s v)) * |x-y| / 10^s := by
  rw [lift,lift,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^s),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ (A.costW s (fun v => ↑(A.W s v)) * |x-y| / 10^s) ?_).trans ?_
  · intro v _
    refine (abs_norm_sub_norm_le _ _).trans ((A.lip s (fun v => ↑(A.W s v)) _ _).trans ?_)
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (by positivity : 0 < (10:ℝ)^s),
      mul_div_assoc]
  · rw [card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem grid_lip {p : ℝ} (hp : 1 ≤ p) (x y : ℝ) (s : ℕ) :
    N p (A.psi s x) ≤ N p (A.psi s y) + A.costW s (fun v => ↑(A.W s v)) * |x-y| / 10^s := by
  let c := A.costW s (fun v => ↑(A.W s v)) * |x-y| / 10^s
  have hc : 0 ≤ c := by have := A.cost_nn s (fun v => ↑(A.W s v)); unfold c; positivity
  have hp' := zero_lt_one.trans_le hp
  refine (N_mono hp' (A.psi_nn s x) (g := fun a => A.psi s y a + c) ?_).trans ?_
  · intro a
    have hh := (le_abs_self _).trans (A.lift_lip s (x+a.val) (y+a.val))
    rw [add_sub_add_right_eq_sub] at hh
    exact sub_le_iff_le_add'.mp hh
  exact (N_add hp (A.psi_nn s y) (fun _ => hc)).trans (by rw [N_const hp' _ hc])


def V (s : ℕ) (c : ℤ) (x : ℝ) (a u : R5 s) :=
  ∑ v ∈ A.words s c, A.W s v * phi s x (a*(A.valAt s v:R5 s)+u)

theorem V_nn (s : ℕ) (c : ℤ) (x : ℝ) (a u : R5 s) : 0 ≤ A.V s c x a u :=
  sum_nonneg fun _ _ => mul_nonneg (A.W_nn ..) (pos ..)

theorem V_shift (s : ℕ) (c : ℤ) (x : ℝ) (a u : R5 s) :
    A.V s c x a u = A.V s c (x+u.val) a 0 := by
  refine sum_congr rfl fun v _ => ?_
  rw [add_zero,add_comm _ u,phi_add]

def massAt (s : ℕ) (c : ℤ) := ∑ v ∈ A.words s c, A.W s v

theorem V_lip (s : ℕ) (c : ℤ) (a : R5 s) (x y : ℝ) :
    A.V s c x a 0 ≤ A.V s c y a 0 +
      A.massAt s c * (Slope.cost s * |x-y| / 10^s) := by
  rw [V,V,massAt,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.W_nn ..)
  apply sub_le_iff_le_add'.mp
  unfold Slope.phi
  refine (le_abs_self _).trans ((Slope.lift_lip _ _ _).trans ?_)
  rw [add_sub_add_right_eq_sub]

def Mesh (s M : ℕ) (f : ℝ → ℝ) (L b : ℝ) :=
  0 < M ∧ ∀ t : ℕ, t ≤ M*5^s → f (t/M)+L*(1/M) ≤ b

theorem mesh {s M : ℕ} {f : ℝ → ℝ} {L b : ℝ} (h : Mesh s M f L b)
    (hp : Function.Periodic f (5^s)) (hl : 0 ≤ L)
    (hh : ∀ x y, f x ≤ f y + L*|x-y|) (x : ℝ) : f x ≤ b := by
  let y := 5^s*Int.fract (x/5^s)
  have he : x-⌊x/5^s⌋ * 5^s = y := by unfold y Int.fract; field_simp
  rw [← hp.sub_zsmul_eq ⌊x/5^s⌋,zsmul_eq_mul,he]
  have hy : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hy' : y ≤ 5^s := mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  let i := ⌊M*y⌋₊
  have hi : i ≤ M*5^s := Nat.floor_le_of_le (by push_cast; gcongr)
  have hM := h.1
  have he' : |y-(i:ℝ)/M| ≤ 1/M := by
    have hh : (i:ℝ)/M ≤ y := (div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact Nat.floor_le (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr hh),sub_le_iff_le_add,← add_div,
      le_div_iff₀ (by positivity),mul_comm,add_comm]
    exact (Nat.lt_floor_add_one _).le
  exact (hh y (i/M)).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left he' hl)).trans
    (h.2 i hi))

def Lpsi (s : ℕ) := A.costW s (fun v => ↑(A.W s v)) / 10^s
def Lval (s : ℕ) (c : ℤ) := A.massAt s c * (Slope.cost s / 10^s)

theorem mass_nn (s : ℕ) (c : ℤ) : 0 ≤ A.massAt s c := sum_nonneg fun _ _ => A.W_nn ..

theorem psi_mesh {M : ℕ} {b : ℝ}
    (h : Mesh s M (fun x => N 3.5 (A.psi s x)) (A.Lpsi s) b) (x : ℝ) :
    N 3.5 (A.psi s x) ≤ b := by
  refine mesh h ?_ (div_nonneg (A.cost_nn ..) (by positivity)) ?_ x
  · intro y
    have he : A.psi s (y+5^s) = A.psi s y := by
      funext a
      unfold psi
      rw [add_right_comm]
      simpa using A.lift_add s (y+a.val) 1
    simp only [he]
  intro y z
  exact (A.grid_lip (by norm_num : (1:ℝ) ≤ 3.5) y z s).trans
    (le_of_eq (by unfold Lpsi; ring))

theorem V_mesh {M : ℕ} {b : ℝ} {a : R5 s} {c : ℤ}
    (h : Mesh s M (fun x => A.V s c x a 0) (A.Lval s c) b) (x : ℝ) :
    A.V s c x a 0 ≤ b := by
  refine mesh h ?_ (mul_nonneg (A.mass_nn ..) (div_nonneg (cost_nonneg _) (by positivity))) ?_ x
  · intro y
    refine sum_congr rfl fun v _ => ?_
    unfold Slope.phi
    rw [add_right_comm y ((5:ℝ)^s),show ∀ z, liftAbs s (z+5^s) = liftAbs s z from fun z => by simpa using CountingV3.lift_add s z 1]
  intro y z
  exact (A.V_lip s c a y z).trans (le_of_eq (by unfold Lval; ring))

end Alphabet

end
end CountingV3.Weighted
