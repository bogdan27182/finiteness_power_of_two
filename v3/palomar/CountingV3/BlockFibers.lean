module

public import CountingV3.BlockSpectrum
public import CountingV3.Nonunit

@[expose] public section


namespace CountingV3.Weighted
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

namespace Alphabet
variable {q : ℝ}
variable (A : Alphabet) {i j s : ℕ}

variable {S : PairGrid.Class} {T H d : ℝ} {k : ℕ}

def Y (S : PairGrid.Class) (s : ℕ) (x : ℝ) (a : R5 s) :=
  if Slope.good S a then A.Q A.m s 0 x a else 0

theorem Y_nn (S : PairGrid.Class) (s : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ A.Y S s x a := by
  unfold Y; split; exact A.Q_nn ..; exact le_rfl

theorem sup_Y (h : A.Core S T H d q) (ht : 1 ≤ T) (hs : A.m ∣ s) (x : ℝ) (a : R5 s) :
    A.Y S s x a ≤ T^s := by
  unfold Y
  split
  · rename_i ha
    refine (A.Q_le ..).trans ?_
    simpa using A.V_top h hs a.val ha.1 ha.2 0 x 0
  exact pow_nonneg (zero_le_one.trans ht) _

theorem split_Y (hi : A.m ∣ i) (hi' : A.m ≤ i) (hj : j ≤ i)
    {a : R5 i} (ha : Slope.good S a) (x : ℝ) :
    ∃ (F : Finset (ℕ × ℕ)) (r : ℕ × ℕ → ℝ) (c : ℕ × ℕ → ℤ) (y : ℕ × ℕ → ℝ),
      (∀ w ∈ F, 0 ≤ r w ∧ ¬(5:ℤ)^A.m ∣ A.valAt i w.1) ∧ (∑ w ∈ F, r w) = A.Y S i x a ∧
      ∀ u : R5 j, A.Y S (i+j) x (Slope.join a u) =
        ∑ w ∈ F, r w * A.V j (c w) (y w) a.val (u*A.valAt i w.1) := by
  obtain ⟨F,r,c,y,hF,hr,he⟩ := A.Q_split hi j a.val x 0 hi'
  refine ⟨F,r,c,y,fun w hw => ⟨(hF w hw).1,(hF w hw).2.resolve_left A.mp.ne'⟩,?_,?_⟩
  · simpa only [Y,ha,if_true,ZMod.natCast_zmod_val] using hr
  intro u
  rw [Y,if_pos ((good_join (A.hm.trans hi') S a u).mpr ha),Slope.join]
  push_cast
  exact he u (Or.inl hj)

theorem V_av (a : R5 j) (c : ℤ) (x : ℝ) :
    av (A.V j c x a) = A.massAt j c * av (Slope.phi j x) := by
  unfold V
  rw [av_sum,massAt,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [av_mul]
  exact congrArg (A.W j v * ·) (av_perm (Equiv.addLeft (a*(A.valAt j v:R5 j))) (Slope.phi j x))

def Small (D : ℝ) (k : ℕ) := ∀ c x, 5^A.m * (A.massAt k c * av (Slope.phi k x)) ≤ 1/2 * D^k

theorem P_low {D : ℝ} (hi : A.m ∣ i) (hm : A.m ≤ j) (hj : j ≤ i)
    (h : A.Small D j) (x : ℝ) (a : R5 i) (u : R5 j) :
    P j (A.Y S (i+j) x) (Slope.join a u) ≤ 1/2*D^j * A.Y S i x a := by
  rw [P_join]
  by_cases ha : Slope.good S a
  · obtain ⟨F,r,c,y,hF,hr,he⟩ := A.split_Y hi (hm.trans hj) hj ha x
    simp_rw [he]
    rw [av_sum,← hr,mul_comm (1/2*D^j),sum_mul]
    refine sum_le_sum fun w hw => ?_
    rw [av_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hF w hw).1
    refine (bounded_mean hm (hF w hw).2 _ (A.V_nn j (c w) (y w) a.val)).trans ?_
    rw [V_av]
    exact h _ _
  simp only [Y,good_join (A.hm.trans (hm.trans hj)),ha,if_false,av_const,mul_zero,le_refl]

theorem fiber_top (h : A.Core S T H d q) (hi : A.m ∣ i) (hm : A.m ≤ j) (hj : j ≤ i)
    (hj' : A.m ∣ j) (x : ℝ) (a : R5 i) (u : R5 j) :
    A.Y S (i+j) x (Slope.join a u) ≤ T^j * A.Y S i x a := by
  by_cases ha : Slope.good S a
  · obtain ⟨F,r,c,y,hF,hr,he⟩ := A.split_Y hi (hm.trans hj) hj ha x
    rw [he,← hr,mul_comm (T^j),sum_mul]
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
      (A.V_top h hj' a.val ha.1 ha.2 _ _ _) (hF w hw).1
  simp only [Y,good_join (A.hm.trans (hm.trans hj)),ha,if_false,mul_zero,le_refl]

theorem high_top (h : A.Core S T H d q) (hi : A.m ∣ i) (hm : A.m ≤ j) (hj : j ≤ i)
    (hj' : A.m ∣ j) (hk : k ≤ j) (x : ℝ) (a : R5 i) (u : R5 j) :
    |high k (A.Y S (i+j) x) (Slope.join a u)| ≤ T^j * A.Y S i x a := by
  have h₀ := A.fiber_top h hi hm hj hj' x a
  have h₁ : P k (A.Y S (i+j) x) (Slope.join a u) ≤ T^j * A.Y S i x a := by
    simp_rw [P,inc_join hk]
    exact (av_mono (fun v => h₀ (inc j v + u))).trans (av_const k _).le
  have h₂ : 0 ≤ P k (A.Y S (i+j) x) (Slope.join a u) := av_nonneg fun _ => A.Y_nn ..
  rw [high,abs_le]
  constructor <;> linarith only [h₀ u,h₁,h₂,A.Y_nn S (i+j) x (Slope.join a u)]

end Alphabet

end
end CountingV3.Weighted
