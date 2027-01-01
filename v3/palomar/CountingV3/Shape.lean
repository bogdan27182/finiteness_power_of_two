module

public import CountingV3.HighExpansion

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! The form of the three upper arguments is preserved by a simultaneous
change of digits in the word, the frequency and the slope. -/
variable {n : ℕ}

structure Shape (n : ℕ) where
  a : R5 n
  p : R5 n
  t : R5 n
  L : R5 n
  B : R5 n
  C : R5 n
  X : R5 n
  Z : R5 n

namespace Shape
variable (S : Shape n)

def valid :=
  IsUnit S.a ∧ IsUnit S.p ∧ (5:R5 n) ∣ S.t ∧ IsUnit S.L ∧ IsUnit S.B ∧
  (5:R5 n) ∣ S.C ∧ IsUnit S.X ∧ IsUnit S.Z

def invPart (v b : R5 n) := (S.B*b + S.C*v)*(S.p+S.t*v)⁻¹
def f (v y : R5 n) := S.a*v + y*(S.p+S.t*v)
def m (v b : R5 n) := S.Z*(S.L*v+S.invPart v b)
def g (v b y : R5 n) := S.Z*(S.a*(S.L*v - S.invPart v b) +
    y*(S.X+S.t*(S.L*v - S.invPart v b)))

def next (z v b y : R5 n) : Shape n :=
  ⟨S.a+S.t*y,S.p+S.t*v,S.t*z,S.L,S.B,S.C-S.t*S.invPart v b,
    S.X+S.t*(S.L*v-S.invPart v b),S.Z⟩

theorem next_valid (hn : 0 < n) (h : S.valid) (z v b y : R5 n) :
    (S.next z v b y).valid :=
  ⟨change_unit hn h.1 h.2.2.1 _,change_unit hn h.2.1 h.2.2.1 _,
    dvd_mul_of_dvd_left h.2.2.1 _,h.2.2.2.1,h.2.2.2.2.1,
    dvd_sub h.2.2.2.2.2.1 (dvd_mul_of_dvd_left h.2.2.1 _),
    change_unit hn h.2.2.2.2.2.2.1 h.2.2.1 _,h.2.2.2.2.2.2.2⟩

theorem cancel (hn : 0 < n) (h : S.valid) (v b : R5 n) :
    (S.p+S.t*v) * S.invPart v b = S.B*b + S.C*v := by
  rw [invPart,mul_left_comm,ZMod.mul_inv_of_unit _ (change_unit hn h.2.1 h.2.2.1 _),mul_one]

theorem inv_next (hn : 0 < n) (h : S.valid) (z v b y V q : R5 n) :
    S.invPart (v+z*V) (b+z*q) = S.invPart v b + z*(S.next z v b y).invPart V q := by
  apply (change_unit hn h.2.1 h.2.2.1 (v+z*V)).mul_left_cancel
  have hh := (S.next z v b y).cancel hn (S.next_valid hn h z v b y) V q
  rw [cancel _ hn h]
  generalize he : S.next z v b y = T at *
  have ht : T.p = S.p+S.t*v := by subst T; rfl
  have hu : T.t = S.t*z := by subst T; rfl
  have hb : T.B = S.B := by subst T; rfl
  have hc : T.C = S.C-S.t*S.invPart v b := by subst T; rfl
  rw [ht,hu,hb,hc] at hh
  linear_combination -(S.cancel hn h v b) - z*hh

theorem positions (hn : 0 < n) (h : S.valid) (z v b y V q u : R5 n) :
    S.f (v+z*V) (y+z*u) = S.f v y + z*(S.next z v b y).f V u ∧
    S.m (v+z*V) (b+z*q) = S.m v b + z*(S.next z v b y).m V q ∧
    S.g (v+z*V) (b+z*q) (y+z*u) = S.g v b y + z*(S.next z v b y).g V q u := by
  simp only [f,m,g,S.inv_next hn h z v b y V q,next]
  exact ⟨by ring,by ring,by ring⟩

end Shape

end
end CountingV3.Projected
