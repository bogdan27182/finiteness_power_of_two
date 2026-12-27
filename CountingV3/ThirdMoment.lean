module

public import CountingV3.BlockMoment

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! The order-three case of the weighted contraction. We use conjugate
exponents 3 and 3/2 for the residual, and retain one third of the lower moment. -/
namespace Alphabet.Third
variable (A : Alphabet) {s : ℕ} {p : ℝ} {f g : R5 s → ℝ}
theorem mixed {M : ℝ} (hp : 2 ≤ p) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hm : 0 ≤ M) (ht : ∀ a, f a ≤ M) :
    av (fun i => f i ^ p * g i) ≤ M^(2*p/3) * (N p f ^ (p*(1/3:ℝ)) * N 1.5 g) := by
  have hp' : 0 < p := by linarith
  let a := p*(1/3:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h₀ : Real.HolderConjugate (3) 1.5 := Real.holderConjugate_iff.mpr (by norm_num)
  have he : N (3) (fun i => f i ^ a) = (N p f)^a := by
    unfold N
    rw [← Real.rpow_mul (av_nonneg fun i => rpow_nonneg (hf i) _),
      show (1/p)*a = 1/(3) by unfold a; field_simp]
    have hh (i) : (f i^a)^(3:ℝ) = f i ^ p := by
      rw [← Real.rpow_mul (hf i),show a*(3)=p by unfold a; ring]
    simp_rw [hh]
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (holder h₀ (f := fun i => f i^a) (fun i => rpow_nonneg (hf i) _) hg) (by positivity))
  rw [← av_mul]
  refine av_mono fun i => ?_
  have hx : f i^p = f i^(2*p/3)*f i^a := by
    rw [← Real.rpow_add_of_nonneg (hf i) (by positivity) ha.le,
      show 2*p/3+a=p by unfold a; ring]
  rw [← mul_assoc,hx]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (hf i) (ht i) (by positivity)) (rpow_nonneg (hf i) _)) (hg i)

variable {i j : ℕ} {b d C D E m : ℝ}

def loss (r : ℕ) (p b d D E : ℝ) :=
  D^(p-2) * ((D*b^r)^(2*p/3) * ((d^r)^(p*(1/3:ℝ))*E))

theorem loss_eq (r : ℕ) (hb : 0 < b) (hd : 0 < d) (hD : 0 < D) (hE : 0 < E)
    (hc : 0 < C) (hm : 0 < m) (p : ℝ) (j : ℕ) :
    (D*b^j)^(p-2)*((D*b^r*b^j)^(2*p/3) *
      ((C*d^r*d^j)^(p*(1/3:ℝ)) * (E*(variance m)^j))) =
    loss r p b d D E * (contraction b d p 3 m)^j * C^(p*(1/3:ℝ)) * (d^(j+j))^p := by
  unfold loss contraction variance
  apply Real.log_injOn_pos
  · rw [Set.mem_Ioi]; positivity
  · rw [Set.mem_Ioi]; positivity
  repeat first
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_div (by positivity) (by positivity)]
    | rw [Real.log_pow]
    | rw [Nat.cast_add]
    | rw [Nat.cast_ofNat]
  ring

theorem absorb (r : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) (hD : 0 < D) (hE : 0 < E)
    (hp : 2 ≤ p) (hm : 0 < m) (h : contraction b d p 3 m < 1) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, j ≤ i → i ≤ j+r → ∀ C : ℝ, 1 ≤ C →
      (D*b^j)^(p-2)*((D*b^i)^(2*p/3) *
        ((C*d^i)^(p*(1/3:ℝ)) * (E*(variance m)^j))) ≤
        (1/2 * (C*d^(i+j)))^p := by
  have hb' := zero_lt_one.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  have hp' : 0 < p := by linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold contraction; positivity) h).const_mul (loss r p b d D E)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^p)))
  refine ⟨n,fun j hj i hi hi' C hc => ?_⟩
  have hc' := zero_lt_one.trans_le hc
  have h₀ (a A : ℝ) (ha : 1 ≤ a) (hA : 0 < A) : A*a^i ≤ A*a^r*a^j := by
    rw [mul_assoc,mul_comm (a^r),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hi') hA.le
  have hv : 0 < variance m := by unfold variance; positivity
  refine le_trans (b := (D*b^j)^(p-2)*((D*b^r*b^j)^(2*p/3) *
      ((C*d^r*d^j)^(p*(1/3:ℝ)) * (E*(variance m)^j)))) ?_ ?_
  · have hh := h₀ b D hb hD
    have hg := h₀ d C hd hc'
    gcongr
  rw [loss_eq r hb' hd' hD hE hc' hm,← mul_assoc (1/2:ℝ),
    Real.mul_rpow (by positivity : 0 ≤ (1/2:ℝ)*C) (by positivity : 0 ≤ d^(i+j)),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hc'.le]
  have h₁ := (hn j hj).le
  have h₂ : C^(p*(1/3:ℝ)) ≤ C^p := rpow_le_rpow_of_exponent_le hc (by linarith)
  have h₃ : d^(j+j) ≤ d^(i+j) := pow_le_pow_right₀ hd (by omega)
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (rpow_le_rpow (by positivity) h₃ hp'.le) (by positivity) (by positivity)

theorem noise_norm (B : R5 s → ℝ) (k : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (hh : N 3 (A.psi s 0) ≤ D) :
    N 1.5 (A.noiseW k B) ≤ (4*(∑ i, B i^2))*((5^k:ℝ)^(1/1.5:ℝ)*D^2) := by
  let S := univ.filter fun ξ : R5 s => ¬5^k ∣ ξ.val
  let G := (5^k:ℝ)^(1/1.5:ℝ)*D^2
  have he (ξ) (hξ : ξ ∈ S) : N 1.5 (fun a => A.psi s 0 (2^s*ξ*a)^2) ≤ G := by
    rw [N_le (by norm_num) (fun _ => sq_nonneg _) (by unfold G; positivity)]
    have h₀ (x : ℝ) (hx : 0 ≤ x) : (x^2)^((1.5):ℝ) = x^(3:ℝ) := by
      rw [← Real.rpow_natCast_mul hx]; norm_num
    unfold G
    simp_rw [fun a => h₀ _ (A.psi_nn s 0 (2^s*ξ*a)), Real.mul_rpow (by positivity : 0 ≤ (5^k:ℝ)^(1/1.5:ℝ))
      (sq_nonneg D),one_div,Real.rpow_inv_rpow (by positivity : 0 ≤ (5:ℝ)^k) (by norm_num : (1.5:ℝ) ≠ 0), h₀ D hd]
    exact (limited_mean ξ (mem_filter.mp hξ).2 (fun a => (A.psi s 0 a)^(3:ℝ))
      (fun a => rpow_nonneg (A.psi_nn ..) _)).trans (mul_le_mul_of_nonneg_left
        ((N_le (by norm_num) (A.psi_nn s 0) hd).mp hh) (by positivity))
  refine (pieces (by norm_num : (1:ℝ) ≤ 1.5) S (fun ξ => 4*B ξ^2) (fun _ => by positivity)
    _ (fun _ _ => sq_nonneg _) he).trans ?_
  rw [← mul_sum,mul_comm G]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; positivity)) (by norm_num))
      (by unfold G; positivity)

theorem envelope {d : ℝ}
    (h₂ : Growth 2 (√2.56365)) (k : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (A : Alphabet) {S T H}, A.Core S T H d 3 → ∀ j : ℕ, A.m ∣ j → ∃ B : R5 j → ℝ,
      (∀ x ξ, ‖ft (Slope.phi j x) ξ‖ ≤ B ξ) ∧
        N 1.5 (A.noiseW k B) ≤ E*(variance d)^j := by
  have hd : 1 ≤ √2.56365 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨B,hB,hb⟩ := h₂
  have hc := cost_nonneg 1
  have hB' := zero_lt_one.trans_le hB
  refine ⟨4*((2+Slope.cost 1)*B)^2*(5^k:ℝ)^(1/1.5:ℝ),by positivity,fun A _ _ _ h j hj => ?_⟩
  have hd₀ := h.2.1
  obtain ⟨F,hF,h₀⟩ := max_energy hd hB hb j
  refine ⟨F,hF,(noise_norm A F k (by positivity) (A.psi_growth (by norm_num) h hj 0)).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans (le_of_eq ?_)
  unfold variance
  rw [mul_pow _ _ 2,mul_pow _ _ j,← pow_mul (√2.56365),Nat.mul_comm j 2,
    pow_mul,Real.sq_sqrt (by norm_num),← pow_mul (d:ℝ) j 2,Nat.mul_comm j 2,pow_mul]
  ring

variable {S : PairGrid.Class} {T H : ℝ} {k M : ℕ}
theorem residual (h : A.Core S T H d 3) (ht : 1 ≤ T)
    (hi : A.m ∣ i) (hj : j ≤ i) (hj' : A.m ∣ j) (hm : A.m ≤ j)
    (hk : k ≤ j) (hp : 2 ≤ p) {B : R5 j → ℝ}
    (hB : ∀ x ξ, ‖ft (Slope.phi j x) ξ‖ ≤ B ξ) (x : ℝ) :
    av (fun a => |high k (A.Y S (i+j) x) a|^p) ≤
      (1*T^j)^(p-2)*((1*T^i)^(2*p/3) *
        (N p (A.Y S i x) ^ (p*(1/3:ℝ)) * (4*5^A.m*N 1.5 (A.noiseW k B)))) := by
  have ht' := zero_lt_one.trans_le ht
  let R (a : R5 i) := 4*5^A.m * A.noiseW k B a.val
  have hg (a) : 0 ≤ R a := mul_nonneg (by positivity) (A.noise_nn ..)
  have hh := mixed hp (A.Y_nn S i x) hg (by positivity) (A.sup_Y h ht hi x)
  unfold R at hh
  rw [N_mul (by norm_num) (by positivity) (fun _ => A.noise_nn ..),N_down hj] at hh
  rw [one_mul,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [av_join (i := i) (j := j),← av_mul]
  refine av_mono fun a => ?_
  have h₀ := interpolate hp (fun _ => abs_nonneg _) (mul_nonneg (by positivity) (A.Y_nn ..))
    (A.high_top h hi hm hj hj' hk x a) (A.high_sq (S := S) hi hm hj hk hB x a)
  refine h₀.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (A.Y_nn ..)]
  have he : A.Y S i x a ^ p = A.Y S i x a ^ (p-2) * A.Y S i x a ^ 2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (A.Y_nn ..) (by linarith : 0 ≤ p-2) (by norm_num),
      sub_add_cancel]
  rw [he]
  ring

theorem high_any (M : ℕ) (hD : 1 ≤ D) (hd : 0 < d) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : contraction T D p 3 d < 1) (k : ℕ) :
    ∃ n : ℕ, ∀ (A : Alphabet) {S H}, A.m = M → A.Core S T H d 3 → ∀ s ≥ n, A.m ∣ s → ∀ C : ℝ, 1 ≤ C → ∀ x,
      (∀ t < s, A.m ∣ t → N p (A.Y S t x) ≤ C*D^t) →
      N p (fun a => |high k (A.Y S s x) a|) ≤ 1/2*(C*D^s) := by
  obtain ⟨E,hE,hN⟩ := envelope (d := d) data.2.1 k
  obtain ⟨n,hn⟩ := absorb M ht hD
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
  refine (residual A h ht hi hij hj (by omega) (by omega : k ≤ j) hp hF x).trans
    (le_trans ?_ (hn j (by omega) i hij hji C hc))
  have := A.mp
  have hh := ih i (by omega) hi
  have h₁ := nn p (A.Y_nn S i x)
  have h₂ := nn 1.5 (A.noise_nn k F)
  rw [mul_assoc (4*5^A.m:ℝ) E]
  gcongr

theorem Y_uniform (hm : 0 < M) (hH : 0 < H) (hD : 1 ≤ D) (hd : 0 < d)
    (hHD : H*1.582161 < D) (ht : 1 ≤ T) (data : LiftData)
    (hp : 2 ≤ p) (hr : contraction T D p 3 d < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Alphabet) {S}, A.m = M → A.Core S T H d 3 → ∀ s, A.m ∣ s → ∀ x, N p (A.Y S s x) ≤ C*D^s := by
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

end Alphabet.Third
end
end CountingV3.Weighted
