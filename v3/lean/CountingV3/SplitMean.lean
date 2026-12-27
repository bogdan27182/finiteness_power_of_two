import CountingV3.Mean

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Use 10^i as the scale for increments of a residue. This amounts
to multiplying the upper digit by a unit, and leaves its law unchanged. -/
variable {i j s : ℕ}

def join (a : R5 i) (u : R5 j) : R5 (i+j) := ↑(a.val + 10^i*u.val)

theorem scale_eq {x y : ℕ} (h : (x:R5 j) = y) :
    (10:R5 (i+j))^i * x = 10^i * y := by
  have he := (ZMod.natCast_eq_natCast_iff ..).mp h
  have hm := he.mul_left' (10^i)
  have hd : 5^(i+j) ∣ 10^i*5^j := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _) dvd_rfl
  have hh := (ZMod.natCast_eq_natCast_iff ..).mpr (hm.of_dvd hd)
  push_cast at hh
  exact hh

theorem join_pack (a : R5 i) (u : R5 j) : join a u = pack a ((2:R5 j)^i*u) := by
  let v := (2:R5 j)^i*u
  have he : (↑(2^i*u.val:ℕ):R5 j) = ↑v.val := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  rw [pow_add,show 10^i*u.val = 5^i*(2^i*u.val) by rw [← mul_assoc,← mul_pow]; norm_num]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp he |>.mul_left' (5^i)).add_left _

theorem av_join (f : R5 (i+j) → ℝ) :
    av f = av (fun a : R5 i => av (fun u : R5 j => f (join a u))) := by
  let w := ((unit_nat j (by decide : ¬5 ∣ 2)).pow i).unit
  rw [av_pack (i := i) (j := j) f]
  congr 1
  funext a
  simp_rw [join_pack]
  exact (av_perm (Units.mulLeft w) (fun u => f (pack a u))).symm

theorem down_join (a : R5 i) (u : R5 j) : down i j (join a u) = a := by
  rw [join_pack,down,pack_val]
  apply ZMod.val_injective
  rw [ZMod.val_natCast,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.val_lt]

theorem av_down (f : R5 i → ℝ) : av (fun a : R5 (i+j) => f (down i j a)) = av f := by
  rw [av_join]
  simp_rw [down_join,av_const]

theorem down_cast (i j : ℕ) (n : ℕ) : down i j n = (n:R5 i) := by
  rw [down,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd n (pow_dvd_pow _ (by omega))

theorem conditional {p : ℝ} (hp : 0 < p) {f : R5 (i+j) → ℝ} {g : R5 i → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (h : ∀ a : R5 i, N p (fun u : R5 j => f (join a u)) ≤ g a) : N p f ≤ N p g := by
  rw [N_le hp hf (nn p hg),N_pow hp hg,av_join]
  exact av_mono fun a => (N_le hp (fun u => hf _) (hg a)).mp (h a)

def phi (s : ℕ) (x : ℝ) (a : R5 s) := liftAbs s (x+a.val)

theorem pos (s : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ phi s x a := lift_nonneg ..

theorem phi_cast (s : ℕ) (x : ℝ) (a : ℕ) : phi s x a = liftAbs s (x+a) :=
  lift_mod _ _ _ _ (ZMod.natCast_zmod_val _)

theorem phi_add (s : ℕ) (x : ℝ) (a b : R5 s) : phi s x (a+b) = phi s (x+a.val) b := by
  rw [phi,phi,add_assoc,← Nat.cast_add]
  exact lift_mod _ _ _ _ (by simp)

theorem phi_join (a : R5 i) (u : R5 j) (x : ℝ) :
    phi (i+j) x (join a u) =
      ∑ k ∈ range (2^i), weight i j k (x+a.val) * phi j (branch i j k (x+a.val)) u := by
  rw [join,phi_cast,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← add_assoc,lift_split]
  rfl

theorem pieces {α : Type} {p : ℝ} (hp : 1 ≤ p) (t : Finset α)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (f : α → R5 j → ℝ) (hf : ∀ a u, 0 ≤ f a u)
    {B : ℝ} (h : ∀ a ∈ t, N p (f a) ≤ B) :
    N p (fun u => ∑ a ∈ t, w a * f a u) ≤ B * (∑ a ∈ t, w a) := by
  refine (N_sum hp t (fun a u => w a * f a u)
    (fun a _ u => mul_nonneg (hw a) (hf a u))).trans ?_
  rw [mul_comm B,sum_mul]
  exact sum_le_sum fun a ha => by
    rw [N_mul (zero_lt_one.trans_le hp) (hw a) (hf a)]
    exact mul_le_mul_of_nonneg_left (h a ha) (hw a)

theorem submult {p A B : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ B)
    (ha : ∀ x, N p (phi i x) ≤ A) (hh : ∀ y, N p (phi j y) ≤ B) (x : ℝ) :
    N p (phi (i+j) x) ≤ B*A := by
  have hp' := zero_lt_one.trans_le hp
  refine (conditional hp' (pos _ _) (g := fun a => B*phi i x a)
    (fun a => mul_nonneg hb (pos ..)) ?_).trans ?_
  · intro a
    simp_rw [phi_join]
    unfold phi
    rw [← weight_sum i j]
    exact pieces hp _ _ (fun k => weight_nonneg ..)
      (fun k => phi j (branch i j k (x+a.val))) (fun _ _ => pos ..) (fun _ _ => hh _)
  rw [N_mul hp' hb (pos i x)]
  exact mul_le_mul_of_nonneg_left (ha _) hb

end
end CountingV3.Slope
