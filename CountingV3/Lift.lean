module

public import CountingV3.Individual
public import EvenPowerDigits.Orthogonality

@[expose] public section


/-! The binary filter and the exact splitting rule for the lifted digit product. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical

theorem product_period (i : ℕ) (x : ℝ) (k : ℤ) :
    digitProduct i (x+k) = digitProduct i x := by
  refine sum_congr rfl fun w _ => ?_
  rw [add_mul,e_add,show (k:ℝ)*w = ↑(k*w:ℤ) by push_cast; rfl,e_int,mul_one]

theorem product_split (i j : ℕ) (x : ℝ) :
    digitProduct (i+j) x = digitProduct i x * digitProduct j (10^i*x) := by
  rw [digitProduct,words_split,digitProduct,digitProduct,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← e_add]
  push_cast
  congr 1
  ring

theorem lift_nonneg (i : ℕ) (x : ℝ) : 0 ≤ liftAbs i x := by
  unfold liftAbs
  positivity

theorem filter_identity (s : ℕ) (c : ℤ) (ξ : ZMod (5^s)) :
    (2:ℂ)^s * transform s c ξ =
      ∑ v ∈ range (2^s), e (-(c:ℝ)*v/2^s) * digitProduct s ((ξ.val+5^s*v)/10^s) := by
    simp only [transform,fiber,sum_filter,digitProduct,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have h := orthogonal (N := 2^s) (by positivity) ((w:ℤ)-c)
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at h
    calc
      _ = e ((ξ.val:ℝ)*w/10^s) * dirichlet (2^s) (((w:ℤ)-c:ℤ) / ((2:ℝ)^s)) := by
        rw [h]; split <;> simp [mul_comm]
      _ = _ := by
        rw [dirichlet,mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [← e_add,← e_add]
        congr 1
        push_cast
        rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]
        field_simp
        ring

theorem filter_bound (s : ℕ) (c : ℤ) (ξ : ZMod (5^s)) :
    ‖transform s c ξ‖ ≤ liftAbs s ξ.val := by
  have he := filter_identity s c ξ
  rw [liftAbs,le_div_iff₀ (by positivity),mul_comm]
  have hb := (congrArg norm he).le.trans (norm_sum_le _ _)
  simpa [norm_mul] using hb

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
    ‖digitProduct i ((x+5^i*a)/10^i)‖ = ‖digitProduct i ((x+5^i*b)/10^i)‖ := by
  obtain ⟨k,hk⟩ := h.dvd
  have ht : (b:ℝ)-a = 2^i*k := by exact_mod_cast hk
  rw [show (x+5^i*(b:ℝ))/10^i = (x+5^i*a)/10^i+k by
        rw [show (10:ℝ) = 2*5 by norm_num,mul_pow]; field_simp; linear_combination 5^i * ht,
      product_period]

theorem lift_add (i : ℕ) (x : ℝ) (a : ℕ) :
    liftAbs i (x+5^i*a) = liftAbs i x := by
  unfold liftAbs
  congr 1
  simpa only [Nat.cast_add,mul_add,add_assoc] using
    residue_sum i _ (mod_product i x) (fun k => a+k)
      (fun _ _ h => (Nat.ModEq.refl a).add_left_cancel h)

theorem lift_mod (i : ℕ) (x : ℝ) (a b : ℕ) (h : (a : ZMod (5^i)) = b) :
    liftAbs i (x+a) = liftAbs i (x+b) := by
  have e (u : ℕ) : liftAbs i (x+u) = liftAbs i (x+(u%5^i:ℕ)) := by
    have hu := lift_add i (x+(u%5^i:ℕ)) (u/5^i)
    have hh : ((u%5^i:ℕ):ℝ) + 5^i*(↑(u/5^i:ℕ):ℝ) = u := by
      exact_mod_cast Nat.mod_add_div u (5^i)
    rwa [add_assoc,hh] at hu
  rw [e a,e b,show a % 5^i = b % 5^i from (ZMod.natCast_eq_natCast_iff ..).mp h]

def branch (i j k : ℕ) (x : ℝ) := (x+5^(i+j)*(k:ℝ))/10^i

def weight (i j k : ℕ) (x : ℝ) := ‖digitProduct i (branch i j k x)‖ / (2:ℝ)^i

theorem weight_nonneg (i j k : ℕ) (x : ℝ) : 0 ≤ weight i j k x := by
  unfold weight
  positivity

theorem weight_sum (i j : ℕ) (x : ℝ) :
    ∑ k ∈ range (2^i), weight i j k x = liftAbs i x := by
  have h : Nat.Coprime (2^i) (5^j) := ((by decide : Nat.Coprime 2 5).pow_left i).pow_right j
  unfold weight branch liftAbs
  rw [← sum_div]
  congr 1
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_assoc] using
    residue_sum i _ (mod_product i x) (fun k => 5^j*k)
      (fun _ _ => Nat.ModEq.cancel_left_of_coprime h)

theorem split_range {A : Type} [AddCommMonoid A] (a b : ℕ) (ha : 0 < a) (f : ℕ → A) :
    ∑ v ∈ range (a*b), f v = ∑ k ∈ range a, ∑ w ∈ range b, f (k+a*w) := by
  rw [← sum_product']
  symm
  have divmod (k w : ℕ) (hk : k ∈ range a) :
      (k+a*w)/a = w ∧ (k+a*w)%a = k :=
    (Nat.div_mod_unique ha).mpr ⟨rfl,mem_range.mp hk⟩
  refine sum_bij' (fun p _ => p.1 + a*p.2) (fun v _ => (v%a,v/a))
    ?_ ?_ ?_ (fun v _ => Nat.mod_add_div v _) (fun _ _ => rfl)
  · rintro ⟨k,w⟩ hp
    obtain ⟨hk,hw⟩ := mem_product.mp hp
    rw [mem_range,mul_comm a b,← Nat.div_lt_iff_lt_mul ha,(divmod k w hk).1]
    exact mem_range.mp hw
  · intro v hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; exact mem_range.mp hv))⟩
  · rintro ⟨k,w⟩ hp
    have h := divmod k w (mem_product.mp hp).1
    exact Prod.ext h.2 h.1

theorem lift_split (i j : ℕ) (x : ℝ) (q : ℕ) :
    liftAbs (i+j) (x+10^i*q) =
      ∑ k ∈ range (2^i), weight i j k x * liftAbs j (branch i j k x + q) := by
  rw [liftAbs,pow_add (2:ℕ),split_range _ _ (by positivity),sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [liftAbs,weight,div_mul_div_comm,← pow_add,mul_sum]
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
  have hs (y : ℝ) : digitProduct (i+j) y = digitProduct j y * digitProduct i (10^j*y) := by
    rw [add_comm,product_split]
  rw [h,hs,mul_div_cancel₀ _ (by positivity),add_assoc,
    show (q:ℝ) + 5^j*w = ↑((q:ℤ)+5^j*w) by push_cast; rfl,
    product_period,norm_mul,mul_comm]

end
end CountingV3
