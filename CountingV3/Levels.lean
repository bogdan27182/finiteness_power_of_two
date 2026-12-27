module

public import CountingV3.Moments

@[expose] public section


/-! Section 4. Split each of the five classes into level sets. Use one
witness length per set. Overlaps are harmless because every sum is
nonnegative. The Markov estimate therefore incurs no union factor. -/
namespace CountingV3
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1500000

/-- At each length j, exp(H j a / v) is the normalized majorant for
slope a. The second bound is its v-th moment on the class. -/
def AffineMoments {l : ℕ} (T : Finset (ZMod (5^l))) (M b v : ℝ)
    (H : ℕ → ZMod (5^l) → ℝ) : Prop :=
  ∀ j ≤ l, (∑ a ∈ T, exp (H j a)) ≤ (5:ℝ)^l ∧
    ∀ a : ℕ, ¬5 ∣ a → (a:ZMod (5^l)) ∈ T → ∀ c : ℤ, ∀ x : ℝ,
      (∑ w ∈ fiber j c, liftAbs j (x+↑(a*w))) ≤
        M * exp (min (j*log b) (j*log 4.17643 + H j a / v))

/-- Uniform moment bounds used to define level sets. The
first-block estimate is for arbitrary translations and shifts. -/
def SlopeEstimates : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ d : ℕ, ∀ l : ℕ, 1 ≤ l →
    ∃ T : Fin 5 → Finset (ZMod (5^l)), (∀ a, ∃ i, a ∈ T i) ∧
      ∀ i, ∃ b u v : ℝ, listed b u v ∧
        Initial (T i) (A * (l:ℝ)^d) u ∧
        ∃ H, AffineMoments (T i) (A * (l:ℝ)^d) b v H

def level {l : ℕ} (T : Finset (ZMod (5^l))) (H : ℕ → ZMod (5^l) → ℝ) (i m : ℕ) :=
  T.filter fun a => (m = 0 ∨ (m:ℝ) ≤ H i a) ∧ ∀ j ≤ l, H j a ≤ m+1

def parts {l : ℕ} (T : Finset (ZMod (5^l))) (H : ℕ → ZMod (5^l) → ℝ) :=
  (range (l+1) ×ˢ range (2*l+1)).image fun z => level T H z.1 z.2

theorem level_count {l : ℕ} (T : Finset (ZMod (5^l))) (H : ℕ → ZMod (5^l) → ℝ) :
    (parts T H).card ≤ (l+1)*(2*l+1) :=
  card_image_le.trans (by rw [card_product,card_range,card_range])

theorem level_cover {l : ℕ} {T : Finset (ZMod (5^l))} {H M b v}
    (h : AffineMoments T M b v H) {a} (ha : a ∈ T) :
    ∃ P ∈ parts T H, a ∈ P := by
  obtain ⟨i,hi,him⟩ := exists_max_image (range (l+1)) (fun j => H j a) ⟨0,by simp⟩
  have he : exp (H i a) ≤ (5:ℝ)^l :=
    (single_le_sum (f := fun z => exp (H i z)) (fun z _ => (exp_pos _).le) ha).trans
      (h i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  have hb : H i a ≤ 2*l := by
    have hh := log_le_log (exp_pos _) he
    rw [log_exp,log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left
      (show log 5 ≤ 2 by linarith only [log5000000.2]) (Nat.cast_nonneg (α := ℝ) l)]
  let m := ⌊H i a⌋₊
  have hm : m ≤ 2*l := Nat.floor_le_of_le (by push_cast; exact hb)
  refine ⟨level T H i m,mem_image.mpr ⟨(i,m),mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩,rfl⟩,
    mem_filter.mpr ⟨ha,?_,fun j hj => (him j (mem_range.mpr (by omega))).trans
      (Nat.lt_floor_add_one _).le⟩⟩
  by_cases hn : 0 ≤ H i a
  · exact Or.inr (Nat.floor_le hn)
  · exact Or.inl (Nat.floor_of_nonpos (not_le.mp hn).le)

theorem level_size {l : ℕ} {T : Finset (ZMod (5^l))} {H M b v}
    (h : AffineMoments T M b v H) {i : ℕ} (hi : i ≤ l) (m : ℕ) :
    ((level T H i m).card:ℝ) ≤ (5:ℝ)^l * exp (-(m:ℝ)) := by
  let P := level T H i m
  have hp : P ⊆ T := filter_subset _ _
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero,neg_zero,exp_zero,mul_one]
    have hc : P.card ≤ 5^l := by simpa only [ZMod.card] using card_le_univ P
    rw [← hm]
    exact_mod_cast hc
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ = ∑ _a ∈ P, exp m := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ P, exp (H i a) :=
      sum_le_sum fun a ha => exp_le_exp.mpr ((mem_filter.mp ha).2.1.resolve_left hm)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => (exp_pos _).le)).trans (h i hi).1

theorem level_affine {l : ℕ} (hl : 1 ≤ l) {T : Finset (ZMod (5^l))} {H M b v}
    (h : AffineMoments T M b v H) (hv : 1 ≤ v) (hm : 0 < M) {N : ℝ} (hn : M * exp 1 ≤ N)
    (i m : ℕ) (j : ℕ) (hj : j ≤ l) :
    AffineBound (level T H i m) j (N * exp (affineLog l j b v (m/l))) := by
  intro a ha hp c x
  obtain ⟨ht,_,hh⟩ := mem_filter.mp hp
  refine ((h j hj).2 a ha ht c x).trans ?_
  have h₀ : 0 < v := by linarith
  have h₁ : H j a / v ≤ (l:ℝ)*(m/l/v)+1 := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
    rw [show (m:ℝ) / v + 1 = (m+v)/v by field_simp]
    exact div_le_div_of_nonneg_right (by linarith only [hh j hj,hv]) h₀.le
  have he : min (j*log b) (j*log 4.17643 + H j a/v) ≤
      1 + affineLog l j b v (m/l) := by
    rw [affineLog,add_min,le_min_iff]
    exact ⟨(min_le_left _ _).trans (by linarith),(min_le_right _ _).trans (by linarith)⟩
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hm.le).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (exp_pos _).le

theorem first_mono {l : ℕ} {P : Finset (ZMod (5^l))} {M N u y : ℝ} (h : FirstBound P M u y)
    (hm : M ≤ N) : FirstBound P N u y := by
  intro k hk J C hc x
  refine (h k hk J C hc x).trans (mul_le_mul_of_nonneg_right hm ?_)
  split <;> positivity

theorem level_estimate (h : SlopeEstimates) : LevelEstimate := by
  obtain ⟨A,hA,d,h⟩ := h
  refine ⟨30 + A*exp 1,by positivity,d+2,fun l hl => ?_⟩
  let M := A*(l:ℝ)^d
  let N := (30+A*exp 1)*(l:ℝ)^(d+2)
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hm : 0 < M := by unfold M; positivity
  have hn : M * exp 1 ≤ N := by
    unfold M N
    rw [pow_add,mul_right_comm A]
    exact mul_le_mul (by linarith)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')) (by positivity) (by positivity)
  have hn' : M ≤ N := (le_mul_of_one_le_right hm.le (one_le_exp_iff.mpr (by norm_num))).trans hn
  obtain ⟨T,ht,hT⟩ := h l hl
  choose b u v hb hf H ha using hT
  let S := univ.biUnion (fun i => parts (T i) (H i))
  refine ⟨S,?_,?_,?_⟩
  · have hs : S.card ≤ 5*((l+1)*(2*l+1)) := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum (s := univ) (fun i _ => level_count (T i) (H i))).trans ?_
      simp
    have hc : (S.card:ℝ) ≤ 5*((l+1)*(2*l+1)) := by exact_mod_cast hs
    refine hc.trans ?_
    change _ ≤ N
    calc
      _ ≤ 30*(l:ℝ)^2 := by nlinarith
      _ ≤ N := by
        unfold N
        rw [pow_add,mul_comm ((l:ℝ)^d)]
        exact mul_le_mul (le_add_of_nonneg_right (by positivity))
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl')) (by positivity) (by positivity)
  · intro a
    obtain ⟨i,hi⟩ := ht a
    obtain ⟨P,hP,hp⟩ := level_cover (ha i) hi
    exact ⟨P,mem_biUnion.mpr ⟨i,mem_univ _,hP⟩,hp⟩
  intro P hp
  obtain ⟨i,_,hP⟩ := mem_biUnion.mp hp
  obtain ⟨⟨j,m⟩,hj,rfl⟩ := mem_image.mp hP
  have hj' : j ≤ l := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hj).1)
  have hu : 1 < u i := lt_of_lt_of_le (by norm_num) (listed_range (hb i)).2.2
  have hv : 1 ≤ v i := by
    have h' := hb i
    rcases h' with ⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩|⟨_,_,h'⟩ <;> rw [h'] <;> norm_num
  refine ⟨b i,u i,v i,m/l,hb i,by positivity,level_affine hl (ha i) hv hm hn j m,?_⟩
  refine first_mono (first_on_part (filter_subset _ _) hm hu (hf i) ?_) hn'
  rw [div_mul_cancel₀ _ (by positivity)]
  exact level_size (ha i) hj' m

end
end CountingV3
