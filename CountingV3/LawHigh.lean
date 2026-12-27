module

public import CountingV3.Model

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape
variable {P Q : Law} {k h R N : ℕ} {B : ℝ}

theorem upper (hn : 10^(k+h) ∣ N) (hn' : 0 < N) (hb : 1 ≤ B)
    (hh : 0 < h) (hq : Q.Model h N) (hi : ∀ c, Shape.Initial R B (Q.total h c))
    {U : R5 k → ℝ} (hu : ∀ z, ∃ P : Law, P.Model k N ∧
      P.total k 0 (2^(k+h)*z) ≤ U z) {D : ℝ} (hd : overhead R B ≤ D) :
    Upper k h U D := by
  intro d
  obtain ⟨P,hp,ht⟩ := hu (first k h d)
  let z := 2^(k+h)*d
  have he : lo k z = 2^(k+h)*(first k h d) := by
    rw [← show first k h z = lo k z from first_val _,map_mul,map_pow,map_ofNat]
  let s := P.selected k 0 (lo k z)
  let e := (Fintype.equivFin ↥s).symm
  have hs (f : P.α → ℝ) : ∑ j, f (e j) = ∑ v ∈ s, f v :=
    (e.sum_comp (fun j => f j.val)).trans (s.sum_attach f)
  let c (v : P.α) := carry k (P.val v-0-rep z)
  refine ⟨_,fun j => Q.total h (c (e j)),fun j => P.mass (e j),
    fun _ => ⟨P.nn _,Q.total_nn _ _⟩,?_,?_,?_⟩
  · rw [hs]
    change P.total k 0 (lo k z) ≤ _
    rw [he]
    exact ht
  · intro ξ t hx
    refine (alias_le (model_mul hp hq) hn ξ hn').trans ?_
    rw [hx,Weighted.Alphabet.inc_scale (j := h),total_times,reduce_val]
    exact (hs (fun v => P.mass v * Q.total h (c v) (t.val:R5 h))).symm.le
  intro i s r hs hr a ha p hp L hL c' x y
  have hh' : 0 ≤ overhead R B := by unfold overhead; positivity
  exact enlarge (inner_nn (Q.total_nn _ _) a p L c' x y) hh'
    (expanded hb hs hh hr a ha p hp L hL c' (hi _) x y) hd

def Pass (P : Law) (R : ℕ) := ∀ c : ℤ, Test (P.total R c)

theorem power (hp : P.Model R N) (ht : P.Pass R) (hd : R ∣ h) :
    ∃ Q : Law, Q.Model h N ∧ ∀ c, Regular R (Q.total h c) := by
  obtain ⟨j,rfl⟩ := hd
  induction j with
  | zero =>
    rw [mul_zero]
    exact ⟨one,model_one _,fun c => Regular.last _ (one.total_nn _ _) (total_one c)⟩
  | succ j ih =>
    rw [Nat.mul_succ,add_comm]
    obtain ⟨Q,hq,hh⟩ := ih
    exact ⟨_,model_mul hp hq,fun c => Regular.step _ (P.total R c)
      ((P.times Q R).total_nn _ _) (P.total_nn _ _) (ht c) _ (layer P Q c hh) (fun _ h => h)⟩

theorem high (hr : 0 < R) (hp : P.Model R N) (ht : P.Pass R)
    (hs : ∀ i ≤ 2*R, ∃ Q : Law, Q.Model i N ∧ ∀ c z, Q.total i c z ≤ B) (h : ℕ) :
    ∃ Q : Law, Q.Model h N ∧ ∀ c, Shape.Initial R B (Q.total h c) := by
  have he : ∃ i j, h = i+j ∧ i ≤ 2*R ∧ (j = 0 ∨ R ≤ i) ∧ R ∣ j := by
    by_cases hh : h < R
    · exact ⟨h,0,by omega,by omega,Or.inl rfl,dvd_zero R⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hh)
    have := Nat.mod_lt j hr
    exact ⟨R+j%R,R*(j/R),by have := Nat.mod_add_div j R; omega,by omega,Or.inr (by omega),
      dvd_mul_right ..⟩
  obtain ⟨i,j,rfl,hi,hj,hd⟩ := he
  obtain ⟨Q,hq,hh⟩ := power hp ht hd
  obtain ⟨A,ha,hA⟩ := hs i hi
  exact ⟨_,model_mul ha hq,fun c => Shape.Initial.start _ (A.total i c) hi hj
    ((A.times Q i).total_nn _ _) (A.total_nn _ _) (hA c) (layer A Q c hh)⟩

end
end CountingV3.Projected.Law
