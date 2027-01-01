module

public import CountingV3.OrdinaryMoment

@[expose] public section


namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Insert the ordinary slope estimate into the original counting proof. -/
variable {s l k : ℕ}

theorem coarse_base (s J : ℕ) (x : ℝ) (a : R5 s) :
    base s J x a ≤ 15^s := by
  rw [base,lower_sum]
  have hc : (fiber s (-(J:ℤ))).card ≤ 5^s := (card_filter_le _ _).trans (words_card s).le
  refine (sum_le_card_nsmul _ _ (3^s:ℝ) ?_).trans ?_
  · intro w _
    unfold Completion.linear
    split_ifs <;> first | exact lift_max .. | positivity
  rw [nsmul_eq_mul,show (15:ℝ) = 5*3 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem base_nn (s J : ℕ) (x : ℝ) (a : R5 s) :
    0 ≤ base s J x a := sum_nonneg fun _ _ => linear_nonneg ..

theorem base_id {S : PairGrid.Class} (hl : 8 ≤ l) {a : R5 (l+k)}
    (ha : down l k a ∈ PairGrid.slopes S l) (J : ℕ) (x : ℝ) :
    base (l+k) J x a = Z S (l+k) J (-x) a := by
  have ht := PairGrid.member (a := a.val) hl (S := S) ha
  by_cases hu : IsUnit a
  · have hg : good S a := ⟨val_unit (by omega) hu,ht⟩
    rw [base,Z,if_pos hg]
    refine sum_congr rfl fun w _ => ?_
    rw [Completion.linear,if_pos hu,neg_mul]
    exact phi_neg x _
  have hn : ¬good S a := fun h => hu (by simpa using unit_nat (l+k) h.1)
  simp [Z,hn,base,Completion.linear,hu]

theorem ordinary {S : PairGrid.Class} {p b D : ℝ}
    (data : LiftData) (hb : 1 ≤ b) (hD : PairGrid.Certificate S b D)
    (hp : 2 ≤ p) (hr : Rate b p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ l : ℕ, ∀ M : ℝ, B ≤ M → Ordinary (PairGrid.slopes S l) p M := by
  obtain ⟨C,hc,h⟩ := ordinary_growth data hb hD hp hr
  have hp' : 0 < p := by linarith
  refine ⟨max C (15^16),hc.trans (le_max_left ..),fun l M hm k hk J x => ?_⟩
  let T := univ.filter fun a => down l k a ∈ PairGrid.slopes S l
  have hc' := (le_max_left ..).trans hm
  have hm' := zero_lt_one.trans_le (hc.trans hc')
  have he : mainScale l k = 3.95541^(l+k) := by
    rw [mainScale,← Nat.cast_add,exp_nat_mul,exp_log (by norm_num)]
  rw [Raw,he]
  by_cases hl : 8 ≤ l
  · have hz := (h (l+k) J (-x)).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
    have hh := (N_le hp' (Z_nn S (l+k) J (-x)) (by positivity)).mp hz
    rw [av,div_le_iff₀ (by positivity),mul_comm _ ((5:ℝ)^(l+k))] at hh
    refine le_trans ?_ hh
    refine le_trans (b := ∑ a ∈ T, (Z S (l+k) J (-x) a)^p) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun a _ _ => rpow_nonneg (Z_nn ..) _))
    exact sum_le_sum fun a ha => le_of_eq (by rw [base_id hl (mem_filter.mp ha).2])
  have hh : (15:ℝ)^(l+k) ≤ M :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15) (by omega : l+k ≤ 16)).trans
      ((le_max_right ..).trans hm)
  have he' : (15:ℝ)^(l+k) ≤ M*3.95541^(l+k) :=
    hh.trans (le_mul_of_one_le_right hm'.le (one_le_pow₀ (by norm_num)))
  refine (sum_le_card_nsmul T _ ((M*3.95541^(l+k))^p)
    (fun a _ => rpow_le_rpow (base_nn ..) ((coarse_base ..).trans he') hp'.le)).trans ?_
  rw [nsmul_eq_mul]
  have ht : T.card ≤ 5^(l+k) := (card_le_univ T).trans (by rw [ZMod.card])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

theorem rates {b u v : ℝ} (h : listed b u v) : Rate b u := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact contract1.1
  · exact contract2.1
  · exact contract3.1
  · exact contract4.1
  · exact contract5.1

theorem ordinary_uniform (G : PairGrid.Classes) (data : LiftData) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i, ∀ l : ℕ, ∀ M : ℝ, B ≤ M →
      Ordinary (PairGrid.slopes (G.S i) l) (G.u i) M := by
  have he (i) := ordinary data (by linarith only [(listed_range (G.params i)).1] : 1 ≤ G.b i)
    (G.grid i) (listed_range (G.params i)).2.2 (rates (G.params i))
  choose B hB h using he
  obtain ⟨a,_,ha⟩ := exists_max_image univ B univ_nonempty
  exact ⟨B a,hB a,fun i l M hm => h i l M ((ha i (mem_univ i)).trans hm)⟩

end
end CountingV3.Slope
