module

public import CountingV3.BlockResidual

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

variable {S : PairGrid.Class} {T p C D d H : ℝ} {M : ℕ} {k : ℕ}

theorem small (hm : 0 < M) (hH : 0 < H) (hD : 1 ≤ D)
    (hr : H*1.582161 < D) (data : LiftData) :
    ∃ k : ℕ, M ∣ k ∧ M ≤ k ∧ ∀ (A : Alphabet) {S T d q}, A.m = M → A.Core S T H d q → A.Small D k := by
  obtain ⟨B,hB,hb⟩ := data.1
  have hD₀ := zero_lt_one.trans_le hD
  have he : H*1.582161/D < 1 :=
    (div_lt_one hD₀).mpr hr
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) he).const_mul (5^M*B)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let k := M*(n+1)
  have hk : M ∣ k := dvd_mul_right ..
  have h₀ := hn k (by unfold k; nlinarith)
  refine ⟨k,hk,by unfold k; nlinarith,fun A _ _ _ _ heq h c x => ?_⟩
  subst M
  have hh : av (Slope.phi k x) ≤ B*1.582161^k := by simpa [N] using hb k x
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_pow] at h₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (A.mass_growth h hk c) hh
    (av_nonneg (pos k x)) (by positivity)) (by positivity : 0 ≤ (5:ℝ)^A.m)).trans ?_
  linarith only [h₀]

theorem low_any (hD : 1 ≤ D) (hs : 2*k ≤ s) (h : A.Small D k) (hm : A.m ∣ s) (hk : A.m ∣ k)
    (hk' : A.m ≤ k) (hp : 2 ≤ p) (x : ℝ)
    (ih : ∀ t < s, A.m ∣ t → N p (A.Y S t x) ≤ C*D^t) :
    N p (P k (A.Y S s x)) ≤ 1/2*(C*D^s) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ s by omega)
  have hD₀ := zero_lt_one.trans_le hD
  have hl := (Nat.dvd_add_iff_left hk).mpr hm
  have hp' : 0 < p := by linarith
  have h₀ : N p (P k (A.Y S (l+k) x)) ≤ 1/2*D^k * N p (A.Y S l x) := by
    rw [← N_mul hp' (by positivity) (A.Y_nn S l x)]
    refine conditional hp' (fun a => av_nonneg fun _ => A.Y_nn ..)
      (fun _ => mul_nonneg (by positivity) (A.Y_nn ..)) ?_
    intro a
    refine (N_mono hp' (fun u => av_nonneg fun _ => A.Y_nn ..)
      (fun u => A.P_low (S := S) hl hk' (by omega) h x a u)).trans ?_
    rw [N_const hp' _ (mul_nonneg (by positivity) (A.Y_nn ..))]
  have := A.mp
  refine h₀.trans ((mul_le_mul_of_nonneg_left (ih l (by omega) hl) (by positivity)).trans ?_)
  rw [pow_add]
  exact le_of_eq (by ring)

theorem half (hm : A.m ∣ s) (n : ℕ) (hs : 2*(n+A.m) ≤ s) :
    ∃ i j : ℕ, s = i+j ∧ A.m ∣ i ∧ A.m ∣ j ∧ j ≤ i ∧ i ≤ j+A.m ∧ n ≤ j := by
  obtain ⟨d,rfl⟩ := hm
  let i := d-d/2
  have h₁ : i+d/2 = d := by unfold i; omega
  have h₂ : d/2 ≤ i := by unfold i; omega
  have h₃ : i ≤ d/2+1 := by unfold i; omega
  refine ⟨A.m*i,A.m*(d/2),by rw [← mul_add,h₁],dvd_mul_right ..,dvd_mul_right ..,
    Nat.mul_le_mul_left _ h₂,?_,?_⟩
  · simpa only [mul_add,mul_one] using Nat.mul_le_mul_left A.m h₃
  have hh : d ≤ d/2 + d/2+1 := by omega
  have h := Nat.mul_le_mul_left A.m hh
  rw [mul_add,mul_add,mul_one] at h
  omega

def Rate (T p : ℝ) := contraction T 4.17643 p 3.5 1.808928 < 1

theorem high_any (M : ℕ) (hD : 1 ≤ D) (hd : 0 < d) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : contraction T D p 3.5 d < 1) (k : ℕ) :
    ∃ n : ℕ, ∀ (A : Alphabet) {S H}, A.m = M → A.Core S T H d 3.5 → ∀ s ≥ n, A.m ∣ s → ∀ C : ℝ, 1 ≤ C → ∀ x,
      (∀ t < s, A.m ∣ t → N p (A.Y S t x) ≤ C*D^t) →
      N p (fun a => |high k (A.Y S s x) a|) ≤ 1/2*(C*D^s) := by
  obtain ⟨E,hE,hN⟩ := envelope (d := d) data.2.1 k
  obtain ⟨n,hn⟩ := Slope.absorb M ht hD
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < 4*5^M*E) hp hd hr
  refine ⟨2*(n+k+M+M),fun A S _ heq h s hs hm C hc x ih => ?_⟩
  subst M
  have hd₀ := zero_lt_one.trans_le hD
  obtain ⟨i,j,rfl,hi,hj,hij,hji,h₀⟩ := A.half hm (n+k+A.m) hs
  obtain ⟨F,hF,hg⟩ := hN A h j hj
  have hp' : 0 < p := by linarith
  have hc' := zero_lt_one.trans_le hc
  have ht' := zero_lt_one.trans_le ht
  rw [N_le hp' (fun a => abs_nonneg _) (by positivity)]
  refine (A.residual h ht hi hij hj (by omega) (by omega : k ≤ j) hp hF x).trans
    (le_trans ?_ (hn j (by omega) i hij hji C hc))
  have := A.mp
  have hh := ih i (by omega) hi
  have h₁ := nn p (A.Y_nn S i x)
  have h₂ := nn 1.75 (A.noise_nn k F)
  rw [mul_assoc (4*5^A.m:ℝ) E]
  gcongr

theorem Y_uniform (hm : 0 < M) (hH : 0 < H) (hD : 1 ≤ D) (hd : 0 < d)
    (hHD : H*1.582161 < D) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : contraction T D p 3.5 d < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Alphabet) {S}, A.m = M → A.Core S T H d 3.5 → ∀ s, A.m ∣ s → ∀ x, N p (A.Y S s x) ≤ C*D^s := by
  obtain ⟨k,hk,hk',h₁⟩ := small hm hH hD hHD data
  obtain ⟨n,hn⟩ := high_any M hD hd ht data hp hr k
  let m := n+2*k
  let C := T^m
  have hc : 1 ≤ C := one_le_pow₀ ht
  have hp' : 0 < p := by linarith
  have ht' := zero_lt_one.trans_le ht
  refine ⟨C,hc,fun A S heq h s => ?_⟩
  subst M
  have hD₀ := zero_lt_one.trans_le hD
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs x
    by_cases h' : s < m
    · refine (N_mono hp' (A.Y_nn S s x) (A.sup_Y h ht hs x)).trans ?_
      rw [N_const hp' _ (by positivity)]
      exact (pow_le_pow_right₀ ht h'.le).trans (le_mul_of_one_le_right
        (zero_le_one.trans hc) (one_le_pow₀ hD))
    have hh := hn A rfl h s (by unfold m at h'; omega) hs C hc x (fun t h₀ ht => ih t h₀ ht x)
    have hl := A.low_any hD (by unfold m at h'; omega : 2*k ≤ s) (h₁ A rfl h) hs hk hk' hp x
      (fun t h₀ ht => ih t h₀ ht x)
    exact (N_decomp hp _ (A.Y_nn S s x) k).trans (by linarith only [hl,hh])

theorem Y_growth (h : A.Scalars S T) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : Rate T p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, A.m ∣ s → ∀ x, N p (A.Y S s x) ≤ C*4.17643^s := by
  obtain ⟨C,hC,hc⟩ := Y_uniform A.mp (by norm_num) (by norm_num) (by norm_num) mass_tests.2.1
    ht data hp (show contraction T 4.17643 p 3.5 1.808928 < 1 from hr)
  exact ⟨C,hC,hc A rfl h.2.1⟩

end Alphabet

end
end CountingV3.Weighted
