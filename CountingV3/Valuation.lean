module

public import CountingV3.Stripping

@[expose] public section


/-! Sum the valuation layers. Extending two places at a time gives a
geometric series directly, without polynomial losses. -/
namespace CountingV3
noncomputable section
open Real Finset Filter EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1000000

def tailRatio : ℝ := 3 * 2.500001 * (5.85:ℝ)^((3.82255:ℝ)-1) / (5*R 3.82255)

theorem tail_pos : 0 < tailRatio := by
  have := posR 3.82255
  unfold tailRatio
  positivity

theorem tail_lt : tailRatio < 1 := by
  have hr := posR 3.82255
  rw [tailRatio,div_lt_iff₀ (by positivity),one_mul]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by norm_num),
    log_rpow (by norm_num),log_mul (by norm_num) hr.ne',logR,
    show (5.85:ℝ) = 5 * 1.17 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [logThree.2,log117.2,log5000000.2,log2500001.1]

theorem extra_places {v n : ℕ} (hv : v ≤ n) :
    places (n-v) + v ≤ places n ∧
    (5.85:ℝ)^(places n-v-places (n-v)) ≤ 5.85 * ((5.85:ℝ)^((3.82255:ℝ)-1))^v := by
  obtain ⟨hl,hu⟩ := places_floor n
  obtain ⟨hl',hu'⟩ := places_floor (n-v)
  rw [Nat.cast_sub hv] at hl' hu'
  have he : places (n-v) + v ≤ places n := by
    apply Nat.le_of_lt_succ
    exact_mod_cast show (places (n-v):ℝ) + v < (places n:ℝ) + 1 by
      linarith only [hl',hu,Nat.cast_nonneg (α := ℝ) v]
  refine ⟨he,?_⟩
  rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_one 5.85]
  simp only [Real.rpow_one]
  rw [show (5.85:ℝ) * (5.85:ℝ)^(((3.82255:ℝ)-1)*(v:ℝ)) =
    (5.85:ℝ)^((1:ℝ)+(3.82255-1)*v) by rw [Real.rpow_add (by norm_num),Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  linarith only [hl,hu']

theorem layer {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ i c, ((fiber i c).card:ℝ) ≤ A * 2.500001^i)
    (hb : ∀ l : ℕ, 1 ≤ l → ∀ J C x, primitive l J C x ≤ B * R 3.82255 ^ l)
    {n v C : ℕ} (hv : v < n) (hc : ¬5 ∣ C) (J : ℕ) :
    ∑ h ∈ unitsIn (n-v), wordSum (places n) J C (5^v*h) 0 ≤
      tailRatio^v * (A * 3 * 5.85 * B * R 3.82255^n * 5^n) := by
  obtain ⟨hs,he⟩ := extra_places hv.le
  have h := strip_sum hA hB ha hb (by omega : 1 ≤ n-v)
    (by omega : places (n-v) ≤ places n-v) hc J v
  rw [Nat.sub_add_cancel (by omega)] at h
  have hr := posR 3.82255
  refine h.trans ?_
  calc
    _ ≤ A * 2.500001^v * (3^v * (3 * (5.85 * ((5.85:ℝ)^((3.82255:ℝ)-1))^v) *
          (B * R 3.82255 ^ (n-v) * 5^(n-v)))) := by gcongr
    _ = _ := by
      have hh (r : ℝ) : r^n = r^(n-v)*r^v := by rw [← pow_add,Nat.sub_add_cancel hv.le]
      rw [hh (R 3.82255),hh 5,tailRatio,div_pow]
      simp only [mul_pow]
      field_simp

theorem to_words (s n J : ℕ) (C : Units5 s) :
    reciprocal s n J C ≤ (∑ h ∈ Ico 1 (5^n), wordSum s (J % 10^s) C.val.val h 0) / 5^n := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun h _ => ?_) (by positivity)
  refine sum_le_sum fun W _ => ?_
  rw [zero_add,phase,ZMod.natCast_zmod_val]
  exact filter_bound ..

theorem reciprocal_bound (h : Balanced) :
    ∃ D : ℝ, 0 < D ∧ ∀ n J (C : Units5 (places n)),
      reciprocal (places n) n J C ≤ D * R 3.82255 ^ n := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨A,hA,ha⟩ := carry_bound
  have hs := summable_geometric_of_lt_one tail_pos.le tail_lt
  let M := ∑' v : ℕ, tailRatio^v
  have hm (n : ℕ) : ∑ v ∈ range n, tailRatio^v ≤ M :=
    hs.sum_le_tsum (range n) (fun _ _ => pow_nonneg tail_pos.le _)
  have hp : 0 < M := lt_of_lt_of_le (by simp) (hm 1)
  refine ⟨M * (A * 3 * 5.85 * B),by positivity,fun n J C => ?_⟩
  refine (to_words _ _ _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  refine (by_valuation n _ (fun h => word_nonneg ..)).trans ?_
  have hr := posR 3.82255
  rw [mul_assoc M,mul_assoc M]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm n) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  have hn := mem_range.mp hv
  have hn' := places_min (by omega : 1 ≤ n)
  exact layer hA hB ha hb hn (val_unit (by omega : 0 < places n) C.isUnit) _

theorem uniform_sum (h : Balanced) : UniformSum := by
  obtain ⟨D,hD,hd⟩ := reciprocal_bound h
  exact ⟨D,hD,Eventually.of_forall fun _ _ _ _ => hd _ _ _⟩

end
end CountingV3
