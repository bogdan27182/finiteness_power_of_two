module

public import CountingV3.PairCarry

@[expose] public section


/-! The two-place rows range over bounded residues, two endpoints
and a finite table. The choice of higher digits is common to the row. -/
namespace CountingV3.PairGrid
noncomputable section
open Real Finset EvenPowerDigits Disc
open scoped Classical
set_option maxHeartbeats 1500000

variable {r q N : ℕ}

def Rows (V : Table r q N) (b : ℝ) (a : ℕ) : Prop :=
  ∀ c < 2^(2+r), ∀ (U : ZMod 100 → ZMod (2^r)), compatible c U →
  ∀ i < 100*(N*5^q), ∀ t ∈ ({0,1} : Finset ℝ),
    (∑ v ∈ fiber 2 c, ∑ k ∈ range 4, upper V (U v)
      (index N q a i v k % (100*(N*5^q))) t) ≤ 4*b^2*eval V c i t

theorem interpolate [NeZero N] {V : Table r q N} {H b : ℝ}
    (h : ∀ c i, 1 ≤ V c i ∧ V c i ≤ H) {a s : ℕ}
    (hR : Rows V b (a%(100*5^q))) (hs : q ≤ s) {c : ℤ} {U : ℕ → ℤ}
    (hc : r ≤ s) (hU : ∀ v ∈ fiber 2 c, (2:ℤ)^(2+s) ∣ (v:ℤ)+100*U v-c)
    (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ v ∈ fiber 2 c, ∑ k ∈ range 4, entry V (U v) (index N s a i v k) t)
      ≤ 4*b^2*eval V c i t := by
  obtain ⟨d,hd,hf,hc',W,hw,he⟩ := finite_carry hc c U hU
  let j := i%(100*(N*5^q))
  have hi : i ≡ j [MOD 100*(N*5^q)] := (Nat.mod_mod _ _).symm
  have ha : a ≡ a%(100*5^q) [MOD 100*5^q] := (Nat.mod_mod _ _).symm
  let f v k := upper V (W (v:ℕ)) (index N q (a%(100*5^q)) j v k % (100*(N*5^q)))
  have hh := hR d hd W hw j (Nat.mod_lt _ (by have := NeZero.pos N; positivity))
  rw [← hf,← hc',← reduced_cast hi] at hh
  have h₀ : (∑ v ∈ fiber 2 c, ∑ k ∈ range 4, f v k 0) ≤ 4*b^2*V c i := by
    simpa [f,eval,mix] using hh 0 (by simp)
  have h₁ : (∑ v ∈ fiber 2 c, ∑ k ∈ range 4, f v k 1) ≤ 4*b^2*V c (i+1) := by
    simpa [f,eval,mix] using hh 1 (by simp)
  calc
    _ ≤ ∑ v ∈ fiber 2 c, ∑ k ∈ range 4, mix t (f v k 0) (f v k 1) := by
      refine sum_le_sum fun v hv => sum_le_sum fun k _ => ?_
      rw [reduce,show index N s a i v k % (100*(N*5^q)) = _ from reduce_index hs ha hi,
        ← he v hv]
      exact cell h _ _ ht
    _ ≤ _ := by
      simp only [mix,eval,sum_add_distrib,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left h₁ ht.1]

def atCell (N i : ℕ) (t : ℝ) := ((i:ℝ)+t)/N

theorem branch_eq [NeZero N] (i a s v k : ℕ) (t : ℝ) :
    branch 2 s k (atCell N i t+↑(a*v)) = point N (index N s a i v k) t := by
  have := NeZero.pos N
  unfold atCell branch point index
  push_cast
  field_simp
  ring

theorem step_eq [NeZero N] (z : ℕ) (t : ℝ) :
    point N z t = atCell N (z/100) (frac z t) := by
  have := NeZero.pos N
  have hh : ((z%100:ℕ):ℝ)+100*((z/100:ℕ):ℝ) = z := by exact_mod_cast Nat.mod_add_div z 100
  unfold point atCell frac
  field_simp
  linarith only [hh]

theorem iterate [NeZero N] {V : Table r q N} {H b : ℝ}
    (h : ∀ c i, 1 ≤ V c i ∧ V c i ≤ H) {a : ℕ}
    (hR : Rows V b (a%(100*5^q))) (hb : 1 ≤ b) (s : ℕ)
    (c : ℤ) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    affine a s c (atCell N i t) ≤ 15^(r+q+2)*b^s * eval V c i t := by
  induction s using Nat.strong_induction_on generalizing c i t with
  | ind s ih =>
    have hp := (eval_bounds h (c:ZMod (2^r)) (i:ZMod (N*5^q)) ht).1
    by_cases hsmall : s ≤ r+q+2
    · exact (coarse ..).trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15) hsmall).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)).trans
          (le_mul_of_one_le_right (by have : 0 < b := zero_lt_one.trans_le hb; positivity) hp)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ s)
    obtain ⟨U,hU,hs⟩ := split a j c
    let B := 15^(r+q+2)*b^j
    have hb' : 0 < b := by linarith
    have hB : 0 ≤ B := by unfold B; positivity
    have h₀ := interpolate h hR (by omega : q ≤ j) (by omega) hU i ht
    rw [hs]
    calc
      _ ≤ B/4 * (∑ v ∈ fiber 2 c, ∑ k ∈ range 4, entry V (U v) (index N j a i v k) t) := by
        rw [mul_sum]
        refine sum_le_sum fun v _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun k _ => ?_
        let z := index N j a i v k
        have h₁ : affine a j (U v) (point N z t) ≤ B * next V (U v) z t := by
          rw [step_eq]
          exact ih j (by omega) (U v) (z/100) (frac_mem z ht)
        rw [weight,branch_eq,entry]
        exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ‖digitProduct 2 (point N z t)‖ / 2^2)).trans
          (le_of_eq (by unfold z; ring))
      _ ≤ B/4 * (4*b^2*eval V c i t) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by unfold B; rw [pow_add b]; ring

theorem all_shifts [NeZero N] {V : Table r q N} {H b : ℝ}
    (h : ∀ c i, 1 ≤ V c i ∧ V c i ≤ H) {a : ℕ}
    (hR : Rows V b (a%(100*5^q))) (hb : 1 ≤ b) (s : ℕ) (c : ℤ) (x : ℝ) :
    affine a s c x ≤ (15^(r+q+2)*H)*b^s := by
  let y := 5^s * Int.fract (x/5^s)
  have hy : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg _)
  let i := ⌊N*y⌋₊
  let t := N*y-i
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),(sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩
  have hn := NeZero.pos N
  have hp : Function.Periodic (liftAbs s) (5^s) :=
    fun z => by simpa using lift_add s z 1
  have he : affine a s c x = affine a s c (atCell N i t) := by
    refine sum_congr rfl fun w _ => ?_
    rw [← hp.sub_zsmul_eq ⌊x/5^s⌋,zsmul_eq_mul,atCell,
      show (i:ℝ)+t = N*y by unfold t; ring,mul_div_cancel_left₀ _ (by positivity)]
    congr 1
    unfold y Int.fract
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    ring
  have hb' := zero_lt_one.trans_le hb
  rw [he,mul_right_comm _ H]
  exact (iterate h hR hb s c i ht).trans (mul_le_mul_of_nonneg_left (eval_bounds h _ _ ht).2
    (by positivity))

end
end CountingV3.PairGrid
