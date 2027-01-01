module

public import CountingV3.PairRows

@[expose] public section

/-! A finite criterion for the supremum part of the five slope classes.
The order-v bound only needs to majorize sums on unit slopes. -/
namespace CountingV3.PairGrid
noncomputable section
open Real Finset EvenPowerDigits Completion
open scoped Classical
set_option maxHeartbeats 1500000

def GridRows (S : Class) (b H : ℝ) :=
  15^8 ≤ H ∧ ∀ a : ℕ, a < 100*5^8 → ¬ 5 ∣ a → (a:R5 8) ∈ S →
    ∃ r q N : ℕ, q ≤ 8 ∧ 0 < N ∧ ∃ (V : Table r q N) (D : ℝ),
      15^(r+q+2)*D ≤ H ∧ (∀ c i, 1 ≤ V c i ∧ V c i ≤ D) ∧ Rows V b (a%(100*5^q))

theorem member {a l : ℕ} (hl : 8 ≤ l) {S : Class} (ha : (a:R5 l) ∈ slopes S l) :
    (a:R5 8) ∈ S := by
  have hm := (mem_filter.mp ha).2.resolve_left (not_lt.mpr hl)
  have he : (((a:R5 l).val):R5 8) = a := by
    rw [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd a (pow_dvd_pow _ hl)
  rwa [he] at hm

theorem pointwise_of_rows {S : Class} {b H : ℝ} (h : GridRows S b H) (hb : 1 ≤ b)
    {l s a : ℕ} (hs : s ≤ l) (ha : ¬5 ∣ a) (hm : (a:R5 l) ∈ slopes S l)
    (c : ℤ) (x : ℝ) : affine a s c x ≤ H * exp (s*log b) := by
  have hb' := zero_lt_one.trans_le hb
  rw [exp_nat_mul,exp_log hb']
  by_cases hl : l < 8
  · have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15) (hs.trans hl.le)
    exact (coarse ..).trans ((hh.trans h.1).trans
      (le_mul_of_one_le_right (le_trans (by positivity) h.1) (one_le_pow₀ hb)))
  let d := a%(100*5^8)
  have hd : ¬ 5 ∣ d := fun he => ha ((Nat.dvd_mod_iff (by decide : 5 ∣ 100*5^8)).mp he)
  have he : (d:R5 8) = a := (ZMod.natCast_eq_natCast_iff ..).mpr
    (Nat.mod_mod_of_dvd _ (dvd_mul_left ..))
  obtain ⟨r,q,N,hq,hN,V,D,hD,hV,hR⟩ :=
    h.2 d (Nat.mod_lt _ (by positivity)) hd (by rw [he]; exact member (by omega) hm)
  have : NeZero N := ⟨hN.ne'⟩
  rw [show d%(100*5^q) = a%(100*5^q) from
    Nat.mod_mod_of_dvd _ (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hq))] at hR
  exact (all_shifts hV hR hb s c x).trans (mul_le_mul_of_nonneg_right hD (by positivity))

theorem of_rows {S : Class} {b H : ℝ} (h : GridRows S b H) (hb : 1 ≤ b) :
    Certificate S b H :=
  ⟨h.1,fun hs ha hm => pointwise_of_rows h hb hs ha hm⟩

theorem pointwise {S : Class} {b H : ℝ} (h : Certificate S b H) (_hb : 1 ≤ b)
    {l s a : ℕ} (hs : s ≤ l) (ha : ¬5 ∣ a) (hm : (a:R5 l) ∈ slopes S l)
    (c : ℤ) (x : ℝ) : affine a s c x ≤ H * exp (s*log b) :=
  h.2 hs ha hm c x

def MomentB {l : ℕ} (T : Finset (R5 l)) (v M : ℝ) :=
  ∀ s ≤ l, ∃ f : R5 l → ℝ, (∀ a, 0 < f a) ∧ Raw T v (M * exp (s*log 4.17643)) f ∧
    ∀ a : ℕ, ¬5 ∣ a → (a:R5 l) ∈ T → ∀ c x, affine a s c x ≤ f a

theorem maximal_of_grid {S : Class} {b H M v : ℝ} {l : ℕ}
    (h : Certificate S b H) (hb : 1 ≤ b) (hv : 0 ≤ v) (hm : H ≤ M)
    (hB : MomentB (slopes S l) v M) : Maximal (slopes S l) b v M := by
  intro s hs
  obtain ⟨f,hf,hR,ha⟩ := hB s hs
  let B := M * exp (s*log b)
  have hp : 0 < M := lt_of_lt_of_le (by positivity) (h.1.trans hm)
  have hB' : 0 < B := by unfold B; positivity
  refine ⟨fun a => min (f a) B,fun a => lt_min (hf a) hB',?_,fun a _ => min_le_right _ _,?_⟩
  · exact (sum_le_sum (s := slopes S l) fun i _ =>
      Real.rpow_le_rpow (lt_min (hf i) hB').le (min_le_left _ _) hv).trans hR
  intro a hu ht c x
  exact le_min (ha a hu ht c x) ((pointwise h hb hs hu ht c x).trans
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le))

/-- The three moment estimates in Sections 5 and 6. -/
def Moments (G : Classes) : Prop :=
  ∃ A : ℝ, G.H ≤ A ∧ ∃ d : ℕ, ∀ l : ℕ, 1 ≤ l → ∀ i,
    let T := slopes (G.S i) l
    let M := A*(l:ℝ)^d
    Ordinary T (G.u i) M ∧ MomentB T (G.v i) M ∧ Quadratic T M

theorem bounds (G : Classes) (h : Moments G) : Bounds := by
  obtain ⟨A,hA,d,h⟩ := h
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ((G.grid 0).1.trans hA)
  refine ⟨A,hp,d,fun l hl => ⟨fun i => slopes (G.S i) l,?_,?_⟩⟩
  · intro a
    obtain ⟨i,hi⟩ := G.cover a.val
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,Or.inr hi⟩⟩
  intro i
  obtain ⟨ho,hm,hq⟩ := h l hl i
  have hb := le_trans (by norm_num : (1:ℝ) ≤ 4.17643) (listed_range (G.params i)).1
  have hv : 0 ≤ G.v i := by
    rcases G.params i with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩ <;> rw [e] <;> norm_num
  have hM : G.H ≤ A*(l:ℝ)^d := hA.trans (le_mul_of_one_le_right hp.le
    (one_le_pow₀ (by exact_mod_cast hl)))
  exact ⟨G.b i,G.u i,G.v i,G.params i,ho,maximal_of_grid (G.grid i) hb hv hM hm,hq⟩

end
end CountingV3.PairGrid
