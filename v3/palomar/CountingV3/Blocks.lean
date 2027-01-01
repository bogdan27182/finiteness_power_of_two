module

public import CountingV3.Lengths
public import CountingV3.Slopes

@[expose] public section


/-! Section 4. A slope cover and estimates for the initial interval and
the single affine blocks imply the bound for the whole primitive sum. -/
namespace CountingV3
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1500000

def FirstBound {l : ℕ} (P : Finset (ZMod (5^l))) (M u y : ℝ) : Prop :=
  ∀ k ≤ l, ∀ J C : ℕ, ¬5 ∣ C → ∀ x : ℝ,
    partialSum l (l+k) J C x P ≤ M *
      (exp (firstLog l k u y) + if k = 0 then 0 else exp (errorLog l k y))

def LevelCover (l : ℕ) (M : ℝ) : Prop :=
  ∃ S : Finset (Finset (ZMod (5^l))), (S.card:ℝ) ≤ M ∧ (∀ a, ∃ P ∈ S, a ∈ P) ∧
    ∀ P ∈ S, ∃ b u v y : ℝ, listed b u v ∧ 0 ≤ y ∧
      (∀ j ≤ l, AffineBound P j (M * exp (affineLog l j b v y))) ∧ FirstBound P M u y

/-- The level estimates in Section 4, for one affine block and the
initial interval on the same level set. The nonunit slopes can be added
to any set, as neither estimate tests them. -/
def LevelEstimate : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ l : ℕ, 1 ≤ l → LevelCover l (A * (l:ℝ)^d)

theorem one_level {l J C : ℕ} (hl : 1 ≤ l) (hc : ¬5 ∣ C) (x : ℝ)
    {M b u v y : ℝ} (hm : 0 < M) (h : listed b u v) (hy : 0 ≤ y)
    {P : Finset (ZMod (5^l))}
    (ha : ∀ j ≤ l, AffineBound P j (M * exp (affineLog l j b v y)))
    (hf : FirstBound P M u y) :
    partialSum l (places l) J C x P ≤
      2 * exp 2 * M^4 * exp (l * score b u v y (fraction u y)) := by
  let k := extra l u y
  obtain ⟨hk,s,hs,hlen⟩ := length_split l (listed_range h).2.2 hy
  have he : (if k = 0 then 0 else exp (errorLog l k y)) ≤ exp (firstLog l k u y) := by
    split
    · exact (exp_pos _).le
    · rename_i hn
      exact exp_le_exp.mpr (projected_le rfl hn)
  have h₀ : partialSum l (l+k) J C x P ≤ M * (2 * exp (firstLog l k u y)) := by
    refine (hf k hk J C hc x).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    linarith only [he]
  have h₁ := extend_part hl (show l ≤ l+k by omega) le_rfl hc J x (ha l le_rfl)
  have h₂ := extend_part hl (show l ≤ l+k+l by omega) le_rfl hc J x (ha l le_rfl)
  have h₃ := extend_part hl (show l ≤ l+k+l+l by omega) hs hc J x (ha s hs)
  rw [hlen]
  let a := affineLog l s b v y
  let f := affineLog l l b v y
  let r := firstLog l k u y
  have hm' : 0 ≤ M * exp f := by positivity
  calc
    _ ≤ M * exp a * (M * exp f * (M * exp f * (M * (2 * exp r)))) :=
      h₃.trans (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left
          (h₁.trans (mul_le_mul_of_nonneg_left h₀ hm')) hm')) (by positivity))
    _ = 2 * M^4 * exp (a+f+f+r) := by simp only [exp_add]; ring
    _ ≤ 2 * M^4 * exp (2+l*score b u v y (fraction u y)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (rounded_score h hlen)) (by positivity)
    _ = _ := by rw [exp_add]; ring

theorem block_estimate (h : LevelEstimate) : BlockEstimate := by
  obtain ⟨A,hA,d,h⟩ := h
  refine ⟨2 * exp 2 * A^5,by positivity,d*5,fun l hl J C x => ?_⟩
  let M := A * (l:ℝ)^d
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨S,hS,hcover,hs⟩ := h l hl
  obtain ⟨Q,hQ,_⟩ := hcover 0
  let f := partialSum l (places l) J C.val.val x
  obtain ⟨P,hP,hmax⟩ := exists_max_image S f ⟨Q,hQ⟩
  obtain ⟨b,u,v,y,hr,hy,ha,hf⟩ := hs P hP
  have hc := val_unit (show 0 < places l by have := places_min hl; omega) C.isUnit
  have hp := one_level (J := J) hl hc x hm hr hy ha hf
  refine ⟨b,u,v,y,hr,hy,?_⟩
  calc
    _ ≤ ∑ Q ∈ S, f Q := sum_parts hcover J C x
    _ ≤ S.card • (2 * exp 2 * M^4 * exp (l * score b u v y (fraction u y))) :=
      sum_le_card_nsmul S f _ (fun Q hQ => (hmax Q hQ).trans hp)
    _ ≤ M * (2 * exp 2 * M^4 * exp (l * score b u v y (fraction u y))) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by unfold M; rw [pow_mul]; ring

end
end CountingV3
