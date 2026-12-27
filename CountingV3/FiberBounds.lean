module

public import CountingV3.OrdinarySplit

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 350000

/-! Bounds on each fixed fiber, before taking the outer slope moment. -/
variable {i j k : ℕ} {S : PairGrid.Class} {b D : ℝ}

theorem H_av (a : R5 j) (c : ℤ) (x : ℝ) :
    av (H c x a) = (fiber j c).card * av (phi j x) := by
  unfold H
  rw [av_sum]
  have he (v : ℕ) : av (fun u => phi j x (a*(v:R5 j)+u)) = av (phi j x) :=
    av_perm (Equiv.addLeft (a*(v:R5 j))) _
  simp_rw [he,sum_const,nsmul_eq_mul]

theorem P_low (hi : 8 ≤ i) (h : j ≤ i) {K : ℝ}
    (hm : ∀ c x, ((fiber j c).card:ℝ) * av (phi j x) ≤ K) (J : ℕ) (x : ℝ)
    (a : R5 i) (u : R5 j) :
    P j (Z S (i+j) J x) (join a u) ≤ K * Z S i J x a := by
  rw [P_join]
  by_cases ha : good S a
  · obtain ⟨T,r,c,y,hT,hr,he⟩ := branches hi h a J x ha
    simp_rw [he]
    rw [av_sum,← hr,mul_comm K,sum_mul]
    refine sum_le_sum fun w hw => ?_
    let F := H (c w) (y w) (a.val:R5 j)
    have h₀ : av (fun u : R5 j => F (u*w.1)) = av F :=
      av_perm (Units.mulRight (unit_nat j (hT w hw).2).unit) F
    rw [av_mul,h₀,H_av]
    exact mul_le_mul_of_nonneg_left (hm _ _) (hT w hw).1
  simp only [Z,good_join hi,ha,if_false,av_const,mul_zero,le_refl]

theorem H_top (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D) (h : j ≤ i)
    {a : R5 i} (ha : good S a) (c : ℤ) (x : ℝ) (u : R5 j) :
    H c x (a.val:R5 j) u ≤ D*b^j := by
  have ht : (a.val:R5 i) ∈ PairGrid.slopes S i := by
    rw [ZMod.natCast_zmod_val]
    exact mem_filter.mpr ⟨mem_univ _,Or.inr ha.2⟩
  have hh := PairGrid.pointwise hD hb h ha.1 ht c (x+u.val)
  rw [exp_nat_mul,exp_log (zero_lt_one.trans_le hb)] at hh
  rw [H_eq]
  apply le_trans _ hh
  refine sum_le_sum fun v _ => le_of_eq (lift_mod _ _ _ _ ?_)
  simp

theorem fiber_top (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hi : 8 ≤ i) (h : j ≤ i) (J : ℕ) (x : ℝ) (a : R5 i) (u : R5 j) :
    Z S (i+j) J x (join a u) ≤ (D*b^j)*Z S i J x a := by
  by_cases ha : good S a
  · obtain ⟨T,r,c,y,hT,hr,he⟩ := branches hi h a J x ha
    rw [he,← hr,mul_comm (D*b^j),sum_mul]
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (H_top hb hD h ha _ _ _) (hT w hw).1
  simp only [Z,good_join hi,ha,if_false,mul_zero,le_refl]

theorem high_top (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hi : 8 ≤ i) (h : j ≤ i) (hk : k ≤ j) (J : ℕ) (x : ℝ) (a : R5 i) (u : R5 j) :
    |high k (Z S (i+j) J x) (join a u)| ≤ (D*b^j)*Z S i J x a := by
  have h₀ := fiber_top hb hD hi h J x a
  have h₁ : P k (Z S (i+j) J x) (join a u) ≤ (D*b^j)*Z S i J x a := by
    simp_rw [P,inc_join hk]
    exact (av_mono (fun v => h₀ (inc j v + u))).trans (av_const k _).le
  have h₂ : 0 ≤ P k (Z S (i+j) J x) (join a u) := av_nonneg fun _ => Z_nn ..
  rw [high,abs_le]
  constructor <;> linarith only [h₀ u,h₁,h₂,Z_nn S (i+j) J x (join a u)]

theorem high_sq (hi : 8 ≤ i) (h : j ≤ i) (hk : k ≤ j)
    {A : R5 j → ℝ} (hA : ∀ x ξ, ‖ft (phi j x) ξ‖ ≤ A ξ) (J : ℕ) (x : ℝ) (a : R5 i) :
    av (fun u : R5 j => |high k (Z S (i+j) J x) (join a u)|^2) ≤
      noise k A a.val * Z S i J x a ^ 2 := by
  by_cases ha : good S a
  · obtain ⟨T,r,c,y,hT,hr,he⟩ := branches hi h a J x ha
    let F w := H (c w) (y w) (a.val:R5 j)
    let L := √(noise k A a.val)
    have hl : 0 ≤ L := sqrt_nonneg _
    have he' : L^2 = noise k A a.val := Real.sq_sqrt (noise_nn ..)
    have h₀ (w) (hw : w ∈ T) :
        N 2 (fun u : R5 j => |high k (F w) (u*w.1)|) ≤ L := by
      have hh := N_perm 2 (Units.mulRight (unit_nat j (hT w hw).2).unit) (fun u => |high k (F w) u|)
      refine hh.le.trans ?_
      rw [N_sq (fun _ => abs_nonneg _) hl,he']
      simp_rw [sq_abs]
      exact noise_bound hk hA _ _ _
    have h₁ (u : R5 j) : |high k (Z S (i+j) J x) (join a u)| ≤
        ∑ w ∈ T, r w * |high k (F w) (u*w.1)| := by
      simp only [high,P,inc_join hk,he]
      rw [av_sum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w hw => ?_)
      rw [av_mul,← mul_sub,abs_mul,abs_of_nonneg (hT w hw).1]
      exact le_of_eq (by rw [show av (fun v : R5 k => F w ((inc j v + u)*w.1)) =
          av (fun v : R5 k => F w (inc j v + u*w.1)) from P_slope hk _ _ (hT w hw).2 u])
    rw [← he',← mul_pow,← N_sq (fun _ => abs_nonneg _) (mul_nonneg hl (Z_nn ..)),← hr]
    refine (N_mono (by norm_num) (fun _ => abs_nonneg _) h₁).trans ?_
    refine (N_sum (by norm_num : (1:ℝ) ≤ 2) T (fun w (u : R5 j) => r w * |high k (F w) (u*w.1)|)
      (fun w hw _ => mul_nonneg (hT w hw).1 (abs_nonneg _))).trans ?_
    rw [mul_comm L,sum_mul]
    refine sum_le_sum fun w hw => ?_
    rw [N_mul (by norm_num) (hT w hw).1 (fun _ => abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h₀ w hw) (hT w hw).1
  simp only [high,P,inc_join hk,Z,good_join hi,ha,if_false,av_const,sub_self,abs_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,le_refl]

end
end CountingV3.Slope
