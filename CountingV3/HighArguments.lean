module

public import CountingV3.Terminal

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n : ℕ}

theorem unit_perturb (hn : 0 < n) {p : R5 n} (hp : IsUnit p) (x : R5 n) :
    IsUnit (p + 5*x) := by
  let f := ZMod.castHom (dvd_pow_self 5 hn.ne') (ZMod 5)
  have he : f (p+5*x) = f p := by
    rw [map_add,map_mul,map_ofNat,show (5:ZMod 5) = 0 by decide,zero_mul,add_zero]
  let _ : Nontrivial (ZMod 5) := ⟨0,1,by decide⟩
  have hu : f p ≠ 0 := (hp.map f).ne_zero
  have hh : ¬5 ∣ (p+5*x).val := by
    rw [← ZMod.natCast_eq_zero_iff,← map_natCast f,ZMod.natCast_zmod_val,he]
    exact hu
  simpa using unit_nat n hh

theorem inv_shift {p z : R5 n} (hp : IsUnit p) (hz : z*z = 0)
    (x : R5 n) :
    (p+z*x)⁻¹ = p⁻¹ - z*x*(p⁻¹)^2 := by
  have hu := ZMod.mul_inv_of_unit p hp
  have he : (p+z*x)*(p⁻¹ - z*x*(p⁻¹)^2) = 1 := by
    linear_combination (1-z*x*p⁻¹)*hu - x^2*(p⁻¹)^2*hz
  have hh := IsUnit.of_mul_eq_one _ he
  exact hh.mul_left_cancel ((ZMod.mul_inv_of_unit _ hh).trans he.symm)

theorem square_zero {a R : ℕ} (h : R ≤ a) :
    (5:R5 (a+R))^a * 5^a = 0 := by
  rw [← pow_add,← Nat.cast_ofNat (R := R5 (a+R)) (n := 5),← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ (by omega)

/-- Integer increments of the lift, the coefficient index and the
second lift. The factor 2^h and fixed translations can be applied
after the linearization. -/
def fArg (a p t V y : R5 n) := a*V + y*(p+t*V)
def mArg (p t L V b : R5 n) := L*V + b*(p+t*V)⁻¹
def gArg (a p t L V b y : R5 n) :=
  (a+t*y)*(L*V - b*(p+t*V)⁻¹) + L*p*y

theorem f_linear {z : R5 n} (hz : z*z = 0) (a p t V y v u : R5 n) :
    fArg a p t (V+z*v) (y+z*u) = fArg a p t V y +
      z*((a+t*y)*v+(p+t*V)*u) := by
  unfold fArg
  linear_combination u*t*v*hz

theorem m_linear {z : R5 n} (hz : z*z = 0) (p t L V b v q : R5 n)
    (hp : IsUnit (p+t*V)) :
    mArg p t L (V+z*v) (b+z*q) = mArg p t L V b +
      z*((L - b*t*((p+t*V)⁻¹)^2)*v + (p+t*V)⁻¹*q) := by
  unfold mArg
  rw [show p+t*(V+z*v) = p+t*V+z*(t*v) by ring,inv_shift hp hz]
  linear_combination -q*t*v*((p+t*V)⁻¹)^2*hz

theorem g_linear {z : R5 n} (hz : z*z = 0) (a p t L V b y v q u : R5 n)
    (hp : IsUnit (p+t*V)) :
    gArg a p t L (V+z*v) (b+z*q) (y+z*u) = gArg a p t L V b y +
      z*((a+t*y)*(L + b*t*((p+t*V)⁻¹)^2)*v - (a+t*y)*(p+t*V)⁻¹*q +
        (L*p+t*(L*V-b*(p+t*V)⁻¹))*u) := by
  unfold gArg
  rw [show p+t*(V+z*v) = p+t*V+z*(t*v) by ring,inv_shift hp hz]
  linear_combination ((a+t*y)*q*t*v*((p+t*V)⁻¹)^2 +
    t*u*(L*v-q*(p+t*V)⁻¹+(b+z*q)*t*v*((p+t*V)⁻¹)^2))*hz

end
end CountingV3.Projected
