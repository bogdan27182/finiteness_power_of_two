import CountingV3.RowGrid

namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n i : ℕ} (S : Shape n)

theorem coefficients (hn : 0 < n) (hv : S.valid) (hi : i ≤ n)
    (ht : cut hi S.t = 0) :
    ∃ (A B C E H T : (R5 i)ˣ) (J : R5 i), ∀ (v : ℕ) (b a : R5 i),
      lo i (S.f v a.val) = A.val*v+B.val*a ∧
      lo i (S.m v b.val) = H.val*v+T.val*b ∧
      lo i (S.g v b.val a.val) = C.val*v+J*b+E.val*a := by
  obtain ⟨ha,hp,ht₀,hL,hB,hC,hX,hZ⟩ := hv
  have hh : IsUnit S.p⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hp)
  have he : IsUnit (S.L-S.C*S.p⁻¹) := by
    rw [sub_eq_add_neg,← mul_neg]
    exact change_unit hn hL hC _
  have hf := change_unit hn hL hC S.p⁻¹
  refine ⟨(ha.map (cut hi)).unit,(hp.map (cut hi)).unit,
    (((hZ.mul ha).mul he).map (cut hi)).unit,((hZ.mul hX).map (cut hi)).unit,
    ((hZ.mul hf).map (cut hi)).unit,((hZ.mul (hB.mul hh)).map (cut hi)).unit,
    cut hi (-(S.Z*S.a*S.B*S.p⁻¹)),fun v b a => ?_⟩
  have hI : cut hi (S.p + S.t*v)⁻¹ = (cut hi S.p)⁻¹ := by
    rw [lo_inv hi (change_unit hn hp ht₀ _),map_add,map_mul,ht,zero_mul,add_zero]
  simp only [f,g,m,invPart,lo_cut hi,IsUnit.unit_spec,map_add,map_mul,map_sub,map_neg,
    hI,lo_inv hi hp,ht,zero_mul,add_zero,map_natCast,ZMod.natCast_zmod_val]
  exact ⟨by ring,by ring,by ring⟩

theorem row (hn : 0 < n) (hv : S.valid) (hi : i ≤ n)
    (ht : cut hi S.t = 0) (c : ℤ) {M : R5 i → ℝ} (hm : ∀ z, 0 ≤ M z)
    (hM : Test M) (x y : ℝ) :
    ∃ t : Row i, ∀ a b, S.value i i c M x y a b ≤ t.entry a b := by
  obtain ⟨A,B,C,E,H,T,J,h⟩ := S.coefficients hn hv hi ht
  obtain ⟨N,hN,he⟩ := hM
  obtain ⟨t,ht',ht⟩ := sample_bound (i := i) hN x
  obtain ⟨u,hu',hu⟩ := sample_bound (i := i) hN y
  have hd : counts i c = counts i (c:ZMod (2^i)).val := by
    unfold counts
    rw [fib_eq i c]
  refine ⟨⟨counts i c,M,sample i N t,sample i N u,A,B,C,E,H,T,0,J,
    fun _ => Nat.cast_nonneg _,hm,by rw [hd]; exact he _ _ ht' _ hu'⟩,fun a b => ?_⟩
  let G (z : R5 i) := phi i x (A.val*z+B.val*a) *
    (M (H.val*z+T.val*b) * phi i y (C.val*z+J*b+E.val*a))
  have hg : S.value i i c M x y a b = ∑ z, counts i c z * G z := by
    rw [← sum_counts]
    exact sum_congr rfl fun v _ => by rw [(h v b a).1,(h v b a).2.1,(h v b a).2.2]
  rw [hg]
  refine sum_le_sum fun z _ => ?_
  simp only [G,Correlations.term,zero_add]
  rw [mul_assoc (counts i c z) (M _),mul_left_comm (M _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ht _) (mul_le_mul_of_nonneg_left (hu _) (hm _))
    (mul_nonneg (hm _) (pos ..)) ((pos ..).trans (ht _))) (Nat.cast_nonneg _)

end
end CountingV3.Projected.Shape
