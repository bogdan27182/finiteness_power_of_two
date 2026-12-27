module

public import CountingV3.Regular

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s r k h R : ℕ} {B : ℝ}

def start (r : ℕ) (a : R5 s) (p : ℕ) (L : R5 (k+h)) : Shape (s+r) :=
  ⟨a.val,p,10^s,L.val,1,0,(L.val:R5 (s+r))*p,2^h⟩

theorem mul_ten (n : ℕ) (hs : 0 < s) : (5:R5 n) ∣ 10^s := by
  rw [show (10:R5 n) = 5*2 by norm_num,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _

theorem start_valid (hs : 0 < s) (hh : 0 < h) (a : R5 s) (ha : ¬5 ∣ a.val)
    (p : ℕ) (hp : ¬5 ∣ p) (L : R5 (k+h)) (hL : IsUnit L) :
    (start r a p L).valid := by
  have hl := unit_nat (s+r) (val_unit (by omega) hL)
  have he : IsUnit (2:R5 (s+r)) := by simpa using unit_nat (s+r) (by decide : ¬5 ∣ 2)
  exact ⟨unit_nat _ ha,unit_nat _ hp,mul_ten _ hs,hl,isUnit_one,dvd_zero _,
    hl.mul (unit_nat _ hp),he.pow _⟩

theorem start_eq (hs : 0 < s) (hh : 0 < h) (hr : h ≤ r)
    (a : R5 s) (p : ℕ) (hp : ¬5 ∣ p) (L : R5 (k+h))
    (c : ℤ) (F : R5 h → ℝ) (x y : ℝ) :
    innerSum s r k h a p L c F x y = (start r a p L).value r h c F x y := by
  have hr' : r ≤ s+r := by omega
  have hh' : h ≤ s+r := by omega
  have hk : h ≤ k+h := by omega
  funext u b
  refine sum_congr rfl fun v _ => ?_
  have hi (n : ℕ) (hn : 0 < n) :=
    change_unit hn (unit_nat n hp) (mul_ten n hs) (v:R5 n)
  have hL : cut hk L = (L.val:R5 h) := cut_lo ..
  simp only [fArg,mArg,gArg,start,f,m,g,invPart,one_mul,zero_mul,add_zero,
    show reduce s r = cut hr' from rfl,show reduce k h = cut hk from rfl,
    lo_cut hr',lo_cut hh',map_add,map_mul,map_sub,map_pow,map_natCast,map_ofNat,
    lo_inv hk (hi _ (by omega)),lo_inv hh' (hi _ (by omega)),hL]
  congr 3
  ring

theorem expanded (hb : 1 ≤ B) (hs : 0 < s) (hh : 0 < h) (hr : h ≤ r)
    (a : R5 s) (ha : ¬5 ∣ a.val) (p : ℕ) (hp : ¬5 ∣ p)
    (L : R5 (k+h)) (hL : IsUnit L)
    (c : ℤ) {F : R5 h → ℝ} (hf : Initial R B F) (x y : ℝ) :
    Expands (innerSum s r k h a p L c F x y) (overhead R B) := by
  rw [start_eq hs hh hr a p hp]
  exact initial _ hb (by omega) (start_valid hs hh a ha p hp L hL)
    (by omega) hr hf c x y

end
end CountingV3.Projected.Shape
