import CountingV3.Polynomial

namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}
theorem polyW_per (s : ℕ) (x : ℝ) (k : ℤ) :
    A.polyW s (x+k) = A.polyW s x := A.per ..

private theorem residue_sum (i : ℕ) (f : ℕ → ℝ)
    (hp : ∀ a b, a ≡ b [MOD 2^i] → f a = f b)
    (g : ℕ → ℕ) (hg : ∀ a b, g a ≡ g b [MOD 2^i] → a ≡ b [MOD 2^i]) :
    ∑ a ∈ range (2^i), f (g a) = ∑ a ∈ range (2^i), f a := by
  let k := fun a => g a % 2^i
  have hm : Set.MapsTo k ↑(range (2^i)) ↑(range (2^i)) :=
    fun a _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hi : Set.InjOn k ↑(range (2^i)) :=
    fun a ha b hb he => (hg a b he).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  exact sum_nbij k (fun a ha => hm ha) hi (surjOn_of_injOn_of_card_le k hm hi le_rfl)
    (fun a _ => hp _ _ (Nat.mod_mod _ _).symm)

private theorem mod_product (i : ℕ) (x : ℝ) (a b : ℕ) (h : a ≡ b [MOD 2^i]) :
    ‖A.polyW i ((x+5^i*a)/10^i)‖ = ‖A.polyW i ((x+5^i*b)/10^i)‖ := by
  obtain ⟨k,hk⟩ := h.dvd
  have ht : (b:ℝ)-a = 2^i*k := by exact_mod_cast hk
  rw [show (x+5^i*(b:ℝ))/10^i = (x+5^i*a)/10^i+k by
        rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]; field_simp; linear_combination 5^i * ht,
      polyW_per]

theorem lift_add (i : ℕ) (x : ℝ) (a : ℕ) :
    A.lift i (x+5^i*a) = A.lift i x := by
  unfold lift
  congr 1
  simpa only [Nat.cast_add,mul_add,add_assoc] using
    residue_sum i _ (A.mod_product i x) (fun k => a+k)
      (fun _ _ h => (Nat.ModEq.refl a).add_left_cancel h)

theorem lift_mod (i : ℕ) (x : ℝ) (a b : ℕ) (h : (a : ZMod (5^i)) = b) :
    A.lift i (x+a) = A.lift i (x+b) := by
  have e (u : ℕ) : A.lift i (x+u) = A.lift i (x+(u%5^i:ℕ)) := by
    have hu := A.lift_add i (x+(u%5^i:ℕ)) (u/5^i)
    have hh : ((u%5^i:ℕ):ℝ) + 5^i*(↑(u/5^i:ℕ):ℝ) = u := by
      exact_mod_cast Nat.mod_add_div u (5^i)
    rwa [add_assoc,hh] at hu
  rw [e a,e b,show a % 5^i = b % 5^i from (ZMod.natCast_eq_natCast_iff ..).mp h]

theorem weight_nonneg (i j k : ℕ) (x : ℝ) : 0 ≤ A.bWeight i j k x := by
  unfold bWeight
  positivity

theorem weight_sum (i j : ℕ) (x : ℝ) :
    ∑ k ∈ range (2^i), A.bWeight i j k x = A.lift i x := by
  have h : Nat.Coprime (2^i) (5^j) := ((by decide : Nat.Coprime 2 5).pow_left i).pow_right j
  unfold bWeight branch lift
  rw [← sum_div]
  congr 1
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc] using
    residue_sum i _ (A.mod_product i x) (fun k => 5^j*k)
      (fun _ _ => Nat.ModEq.cancel_left_of_coprime h)

theorem lift_split (_hi : A.m ∣ i) (hj : A.m ∣ j) (x : ℝ) (q : ℕ) :
    A.lift (i+j) (x+10^i*q) =
      ∑ k ∈ range (2^i), A.bWeight i j k x * A.lift j (branch i j k x + q) := by
  rw [lift,pow_add (2:ℕ),split_range _ _ (by positivity),sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [lift,bWeight,div_mul_div_comm,← pow_add,mul_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  have h : (x+10^i*q+5^(i+j)*((k+2^i*w:ℕ):ℝ))/10^(i+j) =
      (branch i j k x + q + 5^j*w)/10^j := by
    unfold branch
    push_cast
    rw [show (10:ℝ) = 2*5 by norm_num]
    simp only [mul_pow,pow_add]
    field_simp
    ring
  have hs (y : ℝ) : A.polyW (i+j) y = A.polyW j y * A.polyW i (10^j*y) := by
    rw [add_comm,A.polyW_split hj]
  rw [h,hs,mul_div_cancel₀ _ (by positivity),add_assoc,
    show (q:ℝ) + 5^j*w = ↑((q:ℤ)+5^j*w) by push_cast; rfl,
    polyW_per,norm_mul,mul_comm]

def psi (s : ℕ) (x : ℝ) (a : R5 s) := A.lift s (x+a.val)

theorem psi_nn (s : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ A.psi s x a := A.lift_nn ..

theorem psi_cast (s : ℕ) (x : ℝ) (a : ℕ) : A.psi s x a = A.lift s (x+a) :=
  A.lift_mod _ _ _ _ (ZMod.natCast_zmod_val _)

theorem psi_join (hi : A.m ∣ i) (hj : A.m ∣ j) (a : R5 i) (u : R5 j) (x : ℝ) :
    A.psi (i+j) x (join a u) =
      ∑ k ∈ range (2^i), A.bWeight i j k (x+a.val) * A.psi j (branch i j k (x+a.val)) u := by
  rw [Slope.join,A.psi_cast,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← add_assoc,A.lift_split hi hj]
  rfl

end Alphabet

end
end CountingV3.Weighted
