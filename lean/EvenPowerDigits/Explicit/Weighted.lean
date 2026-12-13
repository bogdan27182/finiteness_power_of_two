import EvenPowerDigits.Explicit.Bounds

/-! Section 6. The weighted transfer argument for exceptional digits.
The variable k controls the precision at which we compute the parent
residues. It may be chosen at least as large as the word length. -/

namespace EvenPowerDigits.Explicit

open Finset
open scoped Classical

variable {a j k : ℕ} {u : ℤ} {z : ℝ}

theorem positions_step (x : ℕ) (ha : a < 10) :
    (largePositions (10*x+a)).ncard =
      (largePositions x).ncard + if a < 5 then 0 else 1 := by
  let s := Nat.succ '' largePositions x
  have he : largePositions (10*x+a) = if a < 5 then s else insert 0 s := by
    ext i
    cases i with
    | zero =>
      by_cases h : a < 5 <;>
        simp [h,s,largePositions,digit,Nat.mod_eq_of_lt ha]
      omega
    | succ i =>
      have hd : digit (10*x+a) (i+1) = digit x i := by
        rw [digit,pow_succ',← Nat.div_div_eq_div_mul,
          Nat.mul_add_div (by decide : 0 < 10),Nat.div_eq_of_lt ha,add_zero,digit]
      split <;> simp [largePositions,s,hd]
  have hs : s.ncard = (largePositions x).ncard :=
    Set.ncard_image_of_injective _ Nat.succ_injective
  rw [he]
  split
  · rw [hs,add_zero]
  rw [Set.ncard_insert_of_notMem (by simp)
    ((finite_largePositions x).image Nat.succ),hs]

noncomputable def mass (z : ℝ) (j : ℕ) (u : ℤ) :=
  ∑ x ∈ range (10^j), if (2:ℤ)^j ∣ (x:ℤ)-u then z^(largePositions x).ncard else 0

noncomputable def T (z : ℝ) (k : ℕ) (g : ℤ → ℝ) (u : ℤ) :=
  ∑ a ∈ range 10, if 2 ∣ u - a then
    (if a < 5 then 1 else z) * g (parent k u a) else 0

theorem digits_sum (j : ℕ) (g : ℕ → ℝ) :
    ∑ W ∈ range (10^(j+1)), g W =
      ∑ a ∈ range 10, ∑ x ∈ range (10^j), g (10*x+a) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun p _ => 10*p.2+p.1) (fun W _ => (W%10,W/10)) ?_ ?_ ?_
    (fun W _ => Nat.div_add_mod _ _) (fun _ _ => rfl)
  · intro p hp
    simp only [mem_product,mem_range] at hp
    rw [mem_range,pow_succ]
    omega
  · intro W hW
    simp only [mem_product,mem_range]
    rw [mem_range,pow_succ] at hW
    omega
  intro p hp
  have := mem_range.mp (mem_product.mp hp).1
  apply Prod.ext <;> dsimp <;> omega

theorem divisible_iff (hjk : j ≤ k) (x : ℕ) (hp : 2 ∣ u-a) :
    (2:ℤ)^(j+1) ∣ ((10*x+a:ℕ):ℤ)-u ↔ (2:ℤ)^j ∣ (x:ℤ)-parent k u a := by
  push_cast
  have h := strip j x _ _ _
    ((pow_dvd_pow _ (show j+1 ≤ k+2 by omega)).trans (parent_spec k hp))
  simp only [hit] at h
  split_ifs at h <;> first | contradiction | tauto

theorem mass_succ (z : ℝ) (hjk : j ≤ k) (u : ℤ) :
    mass z (j+1) u = T z k (mass z j) u := by
  rw [mass,digits_sum,T]
  apply sum_congr rfl
  intro a ha
  by_cases hp : 2 ∣ u-(a:ℤ)
  · rw [if_pos hp,mass,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [divisible_iff hjk x hp,positions_step x (mem_range.mp ha)]
    rw [pow_add z]
    split_ifs <;> simp [mul_comm]
  rw [if_neg hp]
  apply sum_eq_zero
  intro x _
  refine if_neg fun hd => hp ?_
  have := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd
  omega

theorem mass_zero (z : ℝ) (u : ℤ) : mass z 0 u = 1 := by
  have he : largePositions 0 = ∅ := by ext; simp [largePositions,digit]
  simp [mass,he]

theorem mass_lower (j K : ℕ) (u : ℤ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ((exceptional j u K).card : ℝ) * z^K ≤ mass z j u := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ x ∈ exceptional j u K,
      if (2:ℤ)^j ∣ (x:ℤ)-u then z^(largePositions x).ncard else 0) ?_ ?_
  · apply sum_le_sum
    intro x hx
    obtain ⟨_,hd,hk⟩ := mem_filter.mp hx
    rw [if_pos hd]
    exact pow_le_pow_of_le_one hz hz' hk
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro x _ _
  split <;> positivity

theorem T_mono {g g' : ℤ → ℝ} (hz : 0 ≤ z) (hg : ∀ i, g i ≤ g' i) (k : ℕ) (u : ℤ) :
    T z k g u ≤ T z k g' u := by
  apply sum_le_sum
  intro a _
  split
  · exact mul_le_mul_of_nonneg_left (hg _) (by split <;> positivity)
  exact le_rfl

theorem T_mul (z : ℝ) (k : ℕ) (g : ℤ → ℝ) (r : ℝ) (u : ℤ) :
    T z k (fun i => g i*r) u = T z k g u * r := by
  rw [T,T,sum_mul]
  apply sum_congr rfl
  intro a _
  split <;> simp only [zero_mul,mul_assoc]

theorem T_split (z : ℝ) (k : ℕ) (g : ℤ → ℝ) (u : ℤ) :
    T z k g u = transfer k g u +
      z * ∑ i ∈ range 5, if 2 ∣ u - ((5+i:ℕ):ℤ) then g (parent k u (5+i:ℕ)) else 0 := by
  rw [T,show 10 = 5+5 by rfl,sum_range_add,transfer,mul_sum]
  congr 1
  · conv_rhs => rw [← sum_range (n := 5) (fun a : ℕ =>
      if 2 ∣ u - a then g (parent k u a) else 0)]
    apply sum_congr rfl
    intro a ha
    rw [if_pos (mem_range.mp ha),one_mul]
  apply sum_congr rfl
  intro a _
  rw [if_neg (by omega : ¬5+a < 5)]
  split <;> simp

theorem T_le {g : ℤ → ℝ} {C : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ C) (hg : ∀ i, g i ≤ C)
    (k : ℕ) (u : ℤ) : T z k g u ≤ transfer k g u + 3*z*C := by
  rw [T_split,show 3*z*C = z*(3*C) by ring]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hz
  calc
    _ ≤ ∑ i ∈ range 5, if 2 ∣ u - ((5+i:ℕ):ℤ) then C else 0 := by
      apply sum_le_sum
      intro i _
      split
      · exact hg _
      exact le_rfl
    _ ≤ 3*C := by
      norm_num [sum_range_succ]
      split_ifs <;> first | omega | linarith

noncomputable def V (v : Array ℕ) (u : ℤ) := weight 30 v u * (1/212729121707205)

theorem V_bounds {v : Array ℕ} (h : checkVector v = true) (u : ℤ) :
    1 ≤ V v u ∧ V v u ≤ C := by
  obtain ⟨hl,hu,_⟩ := certified h 30 le_rfl u
  unfold V C
  constructor <;> linarith only [hl,hu]

theorem T_V {v : Array ℕ} (h : checkVector v = true) (hz : 0 ≤ z)
    (hk : 30 ≤ k) (u : ℤ) : T z k (V v) u ≤ (L+3*C*z)*V v u := by
  have ht : transfer k (V v) u ≤ L * V v u := by
    unfold V
    rw [transfer_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (certified h k hk u).2.2 (by norm_num)
  refine (T_le hz C_pos.le (fun i => (V_bounds h i).2) k u).trans ?_
  rw [add_mul]
  apply add_le_add ht
  have := mul_le_mul_of_nonneg_left (V_bounds h u).1 (show 0 ≤ 3*C*z by
    have := C_pos; positivity)
  linarith only [this]

theorem mass_upper {v : Array ℕ} (h : checkVector v = true) (hz : 0 ≤ z)
    (j : ℕ) (u : ℤ) : mass z j u ≤ V v u * (L+3*C*z)^j := by
  induction j generalizing u with
  | zero => simpa [mass_zero] using (V_bounds h u).1
  | succ j ih =>
    rw [mass_succ z (Nat.le_add_right j 30)]
    refine (T_mono hz ih _ _).trans ?_
    rw [T_mul,pow_succ]
    have := L_pos
    have := C_pos
    exact (mul_le_mul_of_nonneg_right (T_V h hz (by omega : 30 ≤ j+30) u)
      (by positivity : 0 ≤ (L+3*C*z)^j)).trans_eq (by ring)

end EvenPowerDigits.Explicit
