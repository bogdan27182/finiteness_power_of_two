module

public import CountingV3.BlockMass

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable (A : Alphabet) {i j s : ℕ}

/-! Weighted binary filter and Fourier bound. -/
theorem filter_w (s : ℕ) (c : ℤ) (a : R5 s) :
    ‖∑ v ∈ A.words s c, (A.W s v:ℂ) * char5 (a*(A.valAt s v:R5 s))‖ ≤ A.psi s 0 (2^s*a) := by
  let n := 2^s*a.val
  have hc : (n:R5 s) = 2^s*a := by simp [n]
  have he (v : ℕ) : char5 (a*(A.valAt s v:R5 s)) = e ((A.valAt s v:ℝ)*n/10^s) := by
    rw [show a*(A.valAt s v:R5 s) = ↑((a.val:ℤ)*A.valAt s v) by simp,char_cast,chi]
    congr 1
    unfold n
    push_cast
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
    field_simp
  simp_rw [he]
  rw [← hc,A.psi_cast,zero_add]
  have hf : (2:ℂ)^s * (∑ w ∈ A.words s c, (A.W s w:ℂ)*e ((A.valAt s w:ℝ)*n/10^s)) =
      ∑ v ∈ range (2^s), e (-(c:ℝ)*v/2^s) * A.polyW s ((n+5^s*v)/10^s) := by
    simp only [words,sum_filter,polyW,poly,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have h := orthogonal (N := 2^s) (by positivity) (A.valAt s w-c)
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at h
    calc
      _ = (A.W s w:ℂ)*e ((A.valAt s w:ℝ)*n/10^s) *
          dirichlet (2^s) ((↑(A.valAt s w-c):ℝ) / ((2:ℝ)^s)) := by
        rw [h]; split <;> simp [mul_comm]
      _ = _ := by
        rw [dirichlet,mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_assoc, mul_left_comm _ (A.W s w:ℂ),← e_add,← e_add]
        congr 2
        push_cast
        rw [show (10:ℝ)=2*5 by norm_num,mul_pow]
        field_simp
        ring
  rw [lift,le_div_iff₀ (by positivity),mul_comm]
  simpa [norm_mul] using (congrArg norm hf).le.trans (norm_sum_le _ _)

theorem ft_V (c : ℤ) (x : ℝ) (a ξ : R5 s) :
    ‖ft (A.V s c x a) ξ‖ ≤ ‖ft (Slope.phi s x) ξ‖ * A.psi s 0 (2^s*ξ*a) := by
  have he : ft (A.V s c x a) ξ = ft (Slope.phi s x) ξ *
      conj (∑ v ∈ A.words s c, (A.W s v:ℂ) * char5 (ξ*a*(A.valAt s v:R5 s))) := by
    rw [map_sum,mul_sum]
    have hh (v) : ft (Slope.phi s x) ξ * conj ((A.W s v:ℂ) * char5 (ξ*a*(A.valAt s v:R5 s))) =
        (A.W s v:ℂ) * ft (fun u => Slope.phi s x (a*(A.valAt s v:R5 s)+u)) ξ := by
      rw [map_mul,Complex.conj_ofReal,char_conj,ft_shift,
        show ξ*a*(A.valAt s v:R5 s) = a*(A.valAt s v:R5 s)*ξ by ring]
      ring
    simp_rw [hh]
    simp only [ft,V,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,← mul_div_assoc,
      mul_sum,← sum_div,mul_assoc]
    rw [sum_comm]
  rw [he,norm_mul,Complex.norm_conj,mul_assoc (2^s:R5 s)]
  exact mul_le_mul_of_nonneg_left (A.filter_w _ _ _) (norm_nonneg _)

def noiseW (k : ℕ) (B : R5 s → ℝ) (a : R5 s) :=
  ∑ ξ ∈ univ.filter (fun ξ : R5 s => ¬5^k ∣ ξ.val),
    4*B ξ^2 * (A.psi s 0 (2^s*ξ*a))^2

theorem noise_nn (k : ℕ) (B : R5 s → ℝ) (a : R5 s) : 0 ≤ A.noiseW k B a := by
  unfold noiseW; positivity

theorem noise_bound {k : ℕ} (hk : k ≤ s) {B : R5 s → ℝ}
    (ha : ∀ x ξ, ‖ft (Slope.phi s x) ξ‖ ≤ B ξ)
    (a : R5 s) (c : ℤ) (x : ℝ) :
    av (fun u => (high k (A.V s c x a) u)^2) ≤ A.noiseW k B a := by
  rw [← energy,noiseW,sum_filter]
  refine sum_le_sum fun ξ _ => ?_
  have h := ft_bound hk (A.V s c x a) ξ
  split
  · rename_i hξ
    rw [if_neg hξ] at h
    have hh := (A.ft_V c x a ξ).trans (mul_le_mul_of_nonneg_right (ha x ξ) (A.psi_nn ..))
    exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))) 2).trans (le_of_eq (by ring))
  · rename_i hξ
    rw [if_pos (not_not.mp hξ)] at h
    rw [le_antisymm h (norm_nonneg _)]
    simp

theorem noise_norm (B : R5 s → ℝ) (k : ℕ) {D : ℝ} (hd : 0 ≤ D)
    (hh : N 3.5 (A.psi s 0) ≤ D) :
    N 1.75 (A.noiseW k B) ≤ (4*(∑ i, B i^2))*((5^k:ℝ)^(1/1.75:ℝ)*D^2) := by
  let S := univ.filter fun ξ : R5 s => ¬5^k ∣ ξ.val
  let G := (5^k:ℝ)^(1/1.75:ℝ)*D^2
  have he (ξ) (hξ : ξ ∈ S) : N 1.75 (fun a => A.psi s 0 (2^s*ξ*a)^2) ≤ G := by
    rw [N_le (by norm_num) (fun _ => sq_nonneg _) (by unfold G; positivity)]
    have h₀ (x : ℝ) (hx : 0 ≤ x) : (x^2)^((1.75):ℝ) = x^(3.5:ℝ) := by
      rw [← Real.rpow_natCast_mul hx]; norm_num
    unfold G
    simp_rw [fun a => h₀ _ (A.psi_nn s 0 (2^s*ξ*a)), Real.mul_rpow (by positivity : 0 ≤ (5^k:ℝ)^(1/1.75:ℝ))
      (sq_nonneg D),one_div,Real.rpow_inv_rpow (by positivity : 0 ≤ (5:ℝ)^k) (by norm_num : (1.75:ℝ) ≠ 0), h₀ D hd]
    exact (limited_mean ξ (mem_filter.mp hξ).2 (fun a => (A.psi s 0 a)^(3.5:ℝ))
      (fun a => rpow_nonneg (A.psi_nn ..) _)).trans (mul_le_mul_of_nonneg_left
        ((N_le (by norm_num) (A.psi_nn s 0) hd).mp hh) (by positivity))
  refine (pieces (by norm_num : (1:ℝ) ≤ 1.75) S (fun ξ => 4*B ξ^2) (fun _ => by positivity)
    _ (fun _ _ => sq_nonneg _) he).trans ?_
  rw [← mul_sum,mul_comm G]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; positivity)) (by norm_num))
      (by unfold G; positivity)

theorem envelope {d : ℝ}
    (h₂ : Growth 2 (√2.56365)) (k : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (A : Alphabet) {S T H}, A.Core S T H d 3.5 → ∀ j : ℕ, A.m ∣ j → ∃ B : R5 j → ℝ,
      (∀ x ξ, ‖ft (Slope.phi j x) ξ‖ ≤ B ξ) ∧
        N 1.75 (A.noiseW k B) ≤ E*(variance d)^j := by
  have hd : 1 ≤ √2.56365 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  obtain ⟨B,hB,hb⟩ := h₂
  have hc := cost_nonneg 1
  have hB' := zero_lt_one.trans_le hB
  refine ⟨4*((2+Slope.cost 1)*B)^2*(5^k:ℝ)^(1/1.75:ℝ),by positivity,fun A _ _ _ h j hj => ?_⟩
  have hd₀ := h.2.1
  obtain ⟨F,hF,h₀⟩ := max_energy hd hB hb j
  refine ⟨F,hF,(A.noise_norm F k (by positivity) (A.psi_growth (by norm_num) h hj 0)).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans (le_of_eq ?_)
  unfold variance
  rw [mul_pow _ _ 2,mul_pow _ _ j,← pow_mul (√2.56365),Nat.mul_comm j 2,
    pow_mul,Real.sq_sqrt (by norm_num),← pow_mul (d:ℝ) j 2,Nat.mul_comm j 2,pow_mul]
  ring

end Alphabet

end
end CountingV3.Weighted
