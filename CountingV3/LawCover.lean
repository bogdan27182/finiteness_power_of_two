module

public import CountingV3.LawResidue

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape Weighted
variable {w j t m M : ℕ} {D : ℝ} {P Q V : Law}

def Shift (V : Law) (M t : ℕ) :=
  ∀ c : ℤ, ∃ A : Alphabet, A.m = M ∧ A.LowCore ∧
    ∀ z : R5 t, IsUnit z → V.total t c z ≤ distribution A t z

theorem cover (hj : w ≤ j) (hm : m < M) (ht : M ∣ t)
    (hp : P.total w 0 0 ≤ 1.81^w) (hq : 5^m*Q.norm ≤ D) (hv : V.Shift M t)
    {U : R5 (w+(t+m)) → ℝ} (hu : ∀ d ∈ residues (w+(t+m)) w,
      U d ≤ (P.times (V.times Q t) w).total (w+(t+m)) 0 (2^j*d)) :
    Cover M (t+m) j w U D := by
  let r := divide (t+m) w j
  let s := P.selected w 0 0
  let e := (Fintype.equivFin ↥s).symm
  have hs (f : P.α → ℝ) : ∑ l, f (e l) = ∑ v ∈ s, f v :=
    (e.sum_comp (fun j => f j.val)).trans (s.sum_attach f)
  let c (v : P.α) := carry w (P.val v)
  choose A ha hA he using hv
  have hd : 0 ≤ D := (mul_nonneg (by positivity) Q.norm_nn).trans hq
  refine ⟨r,t,by omega,by omega,ht,fun d h => divide_eq hj h,_,
    fun l => A (c (e l)),fun l => D * P.mass (e l),
    fun l => ⟨ha _,hA _,mul_nonneg hd (P.nn _)⟩,?_,fun z => ?_⟩
  · rw [← mul_sum,hs]
    exact mul_le_mul_of_nonneg_left hp hd
  let T := (residues (w+(t+m)) w).filter fun d => lo t (r d) = z
  have hn : (T.card:ℝ) ≤ 5^m := by
    have hh : T.image r ⊆ univ.filter (fun q : R5 (t+m) => lo t q = z) := by
      intro q hq
      obtain ⟨d,h,rfl⟩ := mem_image.mp hq
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have hinj : Set.InjOn r ↑T := (divide_inj hj).mono (filter_subset _ _)
    have h := (card_le_card hh).trans (size z)
    rw [card_image_of_injOn hinj] at h
    exact_mod_cast h
  have h₁ (d) (hd : d ∈ T) : U d ≤
      ∑ v ∈ s, P.mass v * (V.times Q t).total (t+m) (c v) (r d) := by
    have h := (mem_filter.mp hd).1
    refine (hu d h).trans ?_
    have h₀ := P.total_times (V.times Q t) 0 (0:R5 (w+(t+m))) (r d)
    simp only [zero_add,lo,ZMod.val_zero,Nat.cast_zero,rep,mul_zero,sub_zero] at h₀
    rw [divide_eq hj h]
    exact h₀.le
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm,hs (fun v => D*P.mass v * distribution (A (c v)) t z)]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sum,mul_comm D,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (P.nn _)
  have ht' : 0 ≤ distribution (A (c v)) t z := sum_nonneg fun _ _ => Alphabet.W_nn ..
  refine (sum_le_card_nsmul _ _ (distribution (A (c v)) t z * Q.norm) ?_).trans ?_
  · intro d h
    have hz := (mem_filter.mp h).2
    have h₀ : IsUnit z := by
      rw [← hz,lo_cut (by omega : t ≤ t+m)]
      exact (divide_unit (j := j) (mem_filter.mp h).1).map _
    exact (truncated _ _ _ z hz).trans (mul_le_mul_of_nonneg_right (he _ _ h₀) Q.norm_nn)
  rw [nsmul_eq_mul,mul_comm _ Q.norm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn Q.norm_nn).trans hq) ht'

end
end CountingV3.Projected.Law
