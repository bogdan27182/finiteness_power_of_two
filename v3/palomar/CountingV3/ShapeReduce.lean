module

public import CountingV3.Shape

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n r h i : ℕ}

def lo (r : ℕ) (x : R5 n) : R5 r := x.val
def cut (hr : r ≤ n) := ZMod.castHom (pow_dvd_pow 5 hr) (R5 r)

theorem cut_lo (hr : r ≤ n) (x : R5 n) : cut hr x = lo r x := by
  rw [lo,← map_natCast (cut hr),ZMod.natCast_zmod_val]

theorem lo_cut (hr : r ≤ n) (x : R5 n) : lo r x = cut hr x := (cut_lo hr x).symm

theorem lo_comp (_hr : r ≤ n) (hi : i ≤ r) (x : R5 n) :
    lo i (lo r x) = lo i x := by
  rw [lo,lo,lo,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi)

theorem lo_nat (hr : r ≤ n) (x : ℕ) : lo r (x:R5 n) = x := by
  rw [lo_cut hr,map_natCast]

theorem lo_inv (hr : r ≤ n) {x : R5 n} (hx : IsUnit x) :
    cut hr x⁻¹ = (cut hr x)⁻¹ := by
  apply (hx.map (cut hr)).mul_left_cancel
  rw [← map_mul,ZMod.mul_inv_of_unit _ hx,map_one,ZMod.mul_inv_of_unit _ (hx.map _)]

theorem lo_add (hr : i+r ≤ n) (x z : R5 n) :
    lo (i+r) (x+10^i*z) = lo (i+r) x + 10^i*(lo (i+r) z) := by
  rw [lo_cut hr,lo_cut hr,lo_cut hr,map_add,map_mul,map_pow,map_ofNat]

theorem lo_join (hr : i+r ≤ n) (x z : R5 n) :
    lo (i+r) (x+10^i*z) = lo (i+r) x + 10^i*(↑(lo r z).val:R5 (i+r)) := by
  rw [lo_add hr,Weighted.Alphabet.inc_scale (j := r)]
  change _ + 10^i*(↑(lo r (lo (i+r) z)).val:R5 (i+r)) = _
  rw [lo_comp hr (by omega)]

def initArg (i j : ℕ) (x : ℝ) (p : R5 n) := x+(lo (i+j) p).val

theorem lo_phi (hr : i+r ≤ n) (x : ℝ) (p z : R5 n) :
    phi (i+r) x (lo (i+r) (p+10^i*z)) =
      ∑ a ∈ range (2^i), weight i r a (initArg i r x p) *
        phi r (branch i r a (initArg i r x p)) (lo r z) := by
  rw [lo_join hr,Weighted.Alphabet.phi_split]
  rfl

theorem lo_cost (hr : i+r ≤ n) (x : ℝ) (p : R5 n) :
    ∑ a ∈ range (2^i), weight i r a (initArg i r x p) = phi i x (lo i p) := by
  rw [weight_sum,initArg,← lo_comp hr (by omega : i ≤ i+r) p]
  exact (phi_cast i x (lo (i+r) p).val).symm

end
end CountingV3.Projected.Shape
