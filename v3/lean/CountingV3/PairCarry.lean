import CountingV3.PairGrid

/-! Carries and residues for the two-place comparison. -/
namespace CountingV3.PairGrid
noncomputable section
open Real Finset EvenPowerDigits Disc
open scoped Classical
set_option maxHeartbeats 1300000

def affine (a s : ℕ) (c : ℤ) (x : ℝ) :=
  ∑ w ∈ fiber s c, liftAbs s (x + ↑(a*w))

theorem coarse (a s : ℕ) (c : ℤ) (x : ℝ) : affine a s c x ≤ 15^s := by
  have hc : (fiber s c).card ≤ 5^s := (card_filter_le _ _).trans (words_card s).le
  refine le_trans (sum_le_sum (s := fiber s c) fun _ _ => lift_max s _) ?_
  rw [sum_const,nsmul_eq_mul,show (15:ℝ) = 5*3 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem split (a s : ℕ) (c : ℤ) :
    ∃ U : ℕ → ℤ, (∀ v ∈ fiber 2 c, (2:ℤ)^(2+s) ∣ (v:ℤ)+100*U v-c) ∧
      ∀ x, affine a (2+s) c x =
        ∑ v ∈ fiber 2 c, ∑ k ∈ range 4, weight 2 s k (x+↑(a*v)) *
          affine a s (U v) (branch 2 s k (x+↑(a*v))) := by
  obtain ⟨U,hU⟩ := upper_residue 2 s c
  refine ⟨U,?_,?_⟩
  · intro v hv
    let u := (U v : ZMod (2^s)).val
    have hu : (2:ℤ)^s ∣ (u:ℤ)-U v := by
      have h := (ZMod.intCast_eq_intCast_iff (U v) (u:ℤ) (2^s)).mp
        (by rw [Int.cast_natCast,show u = _ from rfl,ZMod.natCast_zmod_val])
      simpa using h.dvd
    have hh := (hU v u).mpr ⟨(mem_filter.mp hv).2,hu⟩
    push_cast at hh
    obtain ⟨m,hm⟩ := hu
    obtain ⟨d,hd⟩ := hh
    refine ⟨d-25*m,?_⟩
    rw [pow_add] at hd ⊢
    linear_combination hd - 100*hm
  intro x
  let f (w : ℕ) := liftAbs (2+s) (x+↑(a*w))
  have he : (∑ W ∈ fiber (2+s) c, f W) =
      ∑ v ∈ fiber 2 c, ∑ V ∈ fiber s (U v), f (v+10^2*V) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,fiber,sum_filter,words_split]
    refine sum_congr rfl fun v _ => ?_
    simp_rw [hU]
    by_cases h : (2:ℤ)^2 ∣ (v:ℤ)-c <;> simp only [h,true_and,false_and,ite_true,ite_false,Complex.ofReal_sum,Complex.ofReal_zero,sum_const_zero]
  refine he.trans (sum_congr rfl fun v _ => ?_)
  simp only [affine,mul_sum]
  rw [sum_comm (s := range 4)]
  refine sum_congr rfl fun w _ => ?_
  unfold f
  rw [show ((a*(v+10^2*w):ℕ):ℝ) = ((a*v:ℕ):ℝ)+10^2*((a*w:ℕ):ℝ) by push_cast; ring,
    ← add_assoc,lift_split]
  rfl

variable {r q N : ℕ}

def compatible (c : ℕ) (U : ZMod 100 → ZMod (2^r)) :=
  ∀ v ∈ fiber 2 c, (2:ℤ)^(2+r) ∣ (v:ℤ) + 100*(U v).val - c

theorem finite_carry {s : ℕ} (hrs : r ≤ s) (c : ℤ) (U : ℕ → ℤ)
    (hU : ∀ v ∈ fiber 2 c, (2:ℤ)^(2+s) ∣ (v:ℤ)+100*U v-c) :
    ∃ d : ℕ, d < 2^(2+r) ∧ fiber 2 c = fiber 2 d ∧ (c:ZMod (2^r)) = d ∧
      ∃ V : ZMod 100 → ZMod (2^r), compatible d V ∧ ∀ v ∈ fiber 2 c, V v = U v := by
  let d := (c:ZMod (2^(2+r))).val
  have hc : (2:ℤ)^(2+r) ∣ (d:ℤ)-c := by
    have h := (ZMod.intCast_eq_intCast_iff c (d:ℤ) _).mp
      (by rw [Int.cast_natCast,show d = _ from rfl,ZMod.natCast_zmod_val] : (c:ZMod (2^(2+r))) = ↑(d:ℤ))
    simpa using h.dvd
  have hf : fiber 2 c = fiber 2 d := by
    have h := (pow_dvd_pow (2:ℤ) (show 2 ≤ 2+r by omega)).trans hc
    ext v
    simp only [fiber,mem_filter]
    constructor
    · rintro ⟨hv,he⟩
      exact ⟨hv,by simpa using dvd_sub he h⟩
    · rintro ⟨hv,he⟩
      exact ⟨hv,by simpa using dvd_add he h⟩
  let V := fun i : ZMod 100 => (U i.val:ZMod (2^r))
  have he (v) (hv : v ∈ fiber 2 c) : V v = U v := by
    unfold V
    rw [ZMod.val_cast_of_lt (show v < 100 from mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1)]
  refine ⟨d,ZMod.val_lt _,hf,?_,V,?_,he⟩
  · rw [← Int.cast_natCast,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    push_cast
    exact (pow_dvd_pow _ (by omega)).trans hc
  intro v hv
  rw [← hf] at hv
  have h₀ : (2:ℤ)^r ∣ ((V v).val:ℤ)-U v := by
    have h := (ZMod.intCast_eq_intCast_iff (U v) ((V v).val:ℤ) (2^r)).mp
      (by rw [Int.cast_natCast,ZMod.natCast_zmod_val,he v hv])
    simpa using h.dvd
  have h₁ := (pow_dvd_pow (2:ℤ) (show 2+r ≤ 2+s by omega)).trans (hU v hv)
  obtain ⟨j,hj⟩ := h₀
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨l,hl⟩ := hc
  refine ⟨k+25*j-l,?_⟩
  rw [pow_add] at hk hl ⊢
  linear_combination hk + 100*hj - hl

def index (N s a i v k : ℕ) := i + N*(a*v+5^(2+s)*k)

theorem shorten {s : ℕ} (h : q ≤ s) :
    5^(2+s) ≡ 5^(2+q) [MOD 100*5^q] := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  have h₀ : 5^l ≡ 1 [MOD 4] := by simpa using (show 5 ≡ 1 [MOD 4] by decide).pow l
  have h₁ := h₀.mul_left' (5^(2+q))
  rw [mul_one] at h₁
  rwa [← add_assoc,pow_add _ (2+q),show 100*5^q = 5^(2+q)*4 by rw [pow_add]; ring]

theorem reduce_index {s a i b d v k : ℕ} (h : q ≤ s)
    (ha : a ≡ b [MOD 100*5^q]) (hi : i ≡ d [MOD 100*(N*5^q)]) :
    index N s a i v k ≡ index N q b d v k [MOD 100*(N*5^q)] := by
  apply hi.add
  rw [mul_left_comm 100]
  exact ((ha.mul_right v).add ((shorten h).mul_right k)).mul_left' N

theorem reduced_cast {i d : ℕ} (hi : i ≡ d [MOD 100*(N*5^q)]) :
    (i:ZMod (N*5^q)) = d :=
  (ZMod.natCast_eq_natCast_iff ..).mpr (hi.of_dvd (dvd_mul_left ..))

end
end CountingV3.PairGrid
