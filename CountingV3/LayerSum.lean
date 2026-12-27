module

public import CountingV3.LayerStep

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n i r h : ℕ} (S : Shape n)

theorem layer_step (hn : 0 < n) (hv : S.valid) (hr : i+r ≤ n) (hh : h ≤ r)
    {F : R5 (i+h) → ℝ} {M : R5 i → ℝ} {P : (R5 h → ℝ) → Prop}
    (hf : ∀ z, 0 ≤ F z) (hm : ∀ z, 0 ≤ M z) (hl : Layer F M P)
    (c : ℤ) (x y : ℝ) (a b : R5 i)
    (he : ∀ v : ℕ, ∀ G, P G → ∀ c x y,
      Expands ((S.next (10^i) v b.val a.val).value r h c G x y) 1) {D : ℝ}
    (hd : S.value i i c M x y a b ≤ D) :
    Expands (fun (u : R5 r) (q : R5 h) =>
      S.value (i+r) (i+h) c F x y (join a u) (join b q)) D := by
  obtain ⟨U,hU⟩ := fiber_real i r c
  refine branches (fiber i c) _ (fun v => S.part i r h v (U v) F x y a b) _
    (fun v => mul_nonneg (pos ..) (mul_nonneg (hm _) (pos ..))) hd
    (fun u q => ⟨S.value_nn hf ..,?_⟩)
    (fun v => S.part_expands hn hv hr hh hf hm hl v (U v) x y a b (he v))
  rw [S.split_value hr hh,hU]
  unfold part
  push_cast
  exact le_rfl

theorem last (hn : 0 < n) (hv : S.valid) (hr : r ≤ n)
    {F : R5 0 → ℝ} (hf : ∀ z, 0 ≤ F z) (hl : ∀ z, F z ≤ 1) (c : ℤ) (x y : ℝ) :
    Expands (S.value r 0 c F x y) 1 := by
  choose e he using S.init_perm hn hv hr
  refine Expands.last _ ⟨c,fun _ => x,e,fun a b => ⟨S.value_nn hf ..,?_⟩⟩
  refine sum_le_sum fun v _ => ?_
  rw [he]
  refine mul_le_of_le_one_right (pos ..) (mul_le_one₀ (hl _) (pos ..) ?_)
  exact (lift_max 0 _).trans (by norm_num)

theorem short {M : R5 i → ℝ} {B : ℝ} (hb : 1 ≤ B) (hm : ∀ z, 0 ≤ M z)
    (hM : ∀ z, M z ≤ B) (c : ℤ) (x y : ℝ) (a b : R5 i) :
    S.value i i c M x y a b ≤ B*45^i := by
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^i * (B * 3^i)) (fun v _ => ?_)).trans ?_
  · exact mul_le_mul (lift_max ..) (mul_le_mul (hM _) (lift_max ..) (pos ..) (by linarith))
      (mul_nonneg (hm _) (pos ..)) (by positivity)
  have he : (fiber i c).card ≤ 5^i := (card_filter_le ..).trans_eq (words_card i)
  rw [nsmul_eq_mul]
  have := zero_lt_one.trans_le hb
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)).trans ?_
  push_cast
  rw [show (45:ℝ) = 5 * (3*3) by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end
end CountingV3.Projected.Shape
