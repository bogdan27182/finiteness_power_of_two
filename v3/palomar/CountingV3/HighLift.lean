module

public import CountingV3.HighIdentity

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s w r k h : ℕ}

def reduce (k h : ℕ) := ZMod.castHom (pow_dvd_pow 5 (show h ≤ k+h by omega)) (R5 h)
def first (k h : ℕ) := ZMod.castHom (pow_dvd_pow 5 (show k ≤ k+h by omega)) (R5 k)

theorem reduce_val (x : R5 (k+h)) : reduce k h x = (x.val:R5 h) := by
  rw [← map_natCast (reduce k h),ZMod.natCast_zmod_val]

theorem first_val (x : R5 (k+h)) : first k h x = (x.val:R5 k) := by
  rw [← map_natCast (first k h),ZMod.natCast_zmod_val]

theorem lift_increment (x : ℝ) (p q : R5 (k+h)) :
    phi (k+h) x (p+10^k*q) =
      ∑ n ∈ range (2^k), weight k h n (x+p.val) *
        phi h (branch k h n (x+p.val)) (reduce k h q) := by
  rw [reduce_val,Weighted.Alphabet.inc_scale (j := h)]
  exact Weighted.Alphabet.phi_split ..

theorem cost_increment (x : ℝ) (p : R5 (k+h)) :
    ∑ n ∈ range (2^k), weight k h n (x+p.val) = phi k x (first k h p) := by
  rw [weight_sum,first_val,phi_cast]

def innerSum (s r k h : ℕ) (a : R5 s) (p : ℕ) (L : R5 (k+h)) (c : ℤ)
    (F : R5 h → ℝ) (x y : ℝ) (u : R5 r) (b : R5 h) :=
  ∑ v ∈ fiber r c, phi r x (reduce s r (fArg a.val p (10^s) v u.val)) *
    (F (reduce k h (2^h*mArg p (10^s) L v b.val)) *
      phi h y (reduce k h (2^h*gArg a.val p (10^s) L v b.val u.val)))

theorem first_D (s r k h B p : ℕ) (m : ℤ) :
    first k h (lowD (s+r) (k+h) B p m) = lowD (s+r) k B p m := by
  rw [lowD,phaseD,map_mul,map_mul,map_pow,map_ofNat,map_intCast,map_natCast]; rfl

theorem cost_low (s r k h B p : ℕ) (m : ℤ) (a : R5 s) :
    (∑ n ∈ range (2^s), weight s r n (0+((a.val:R5 (s+r))*(p:R5 (s+r))).val)) =
        phi s 0 (a*p) ∧
    (∑ n ∈ range (2^k), weight k h n (0+
      (2^(k+h)*lowD (s+r) (k+h) B p m*(a.val:R5 (k+h))).val)) =
        phi k 0 (2^(k+h)*(a.val:R5 k)*lowD (s+r) k B p m) := by
  rw [cost_increment,cost_increment,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val,
    map_mul,map_mul,map_pow,map_ofNat,map_natCast,first_D,mul_right_comm]
  exact ⟨rfl,rfl⟩

end
end CountingV3.Projected
