import EvenPowerDigits.Search.Equivalence

namespace EvenPowerDigits.Search.AnyWeight


open Finset Lift Recipes

/-!
The weight search with no bound on its depth or on the exponent.
At each nonzero choice the remaining weight decreases. At a zero
choice the exponent is fixed and its distance from the current depth
decreases. At depth e the zero choice is known to fail with digit 5.
The other four choices are still tried whenever the budget allows.
-/

variable {N h j e d z m : ℕ}

theorem height (hj : 0 < j) (hn : Node N j e) : j ≤ e := by
  have he : 0 < e := by
    have := (hn.parent (by decide : 0 < 1) hj).first
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at this
  by_contra! H
  have bad := (hn.good.take H).congr
    (R_short_congr (Nat.succ_pos e) H (Nat.ModEq.refl e))
  have := bad e (Nat.lt_succ_self _)
  rw [R_succ,forced_five _ he] at this
  omega

def cost (d : ℕ) := if d = 0 then 0 else 1

def enabled (h j e d : ℕ) := cost d ≤ h ∧ (d = 0 → j < e) ∧ byStride j e d < 5

instance (h j e d : ℕ) : Decidable (enabled h j e d) := by
  unfold enabled
  infer_instance

theorem smaller (ok : enabled h j e d) :
    Prod.Lex (· < ·) (· < ·)
      (h-cost d,e+period j*d-(j+1)) (h,e-j) := by
  by_cases hd : d = 0
  · have := ok.2.1 hd
    subst d
    simp only [cost,if_true,Nat.sub_zero,mul_zero,add_zero]
    exact .right _ (by omega)
  have := ok.1
  unfold cost at *
  rw [if_neg hd] at this ⊢
  exact .left _ _ (by omega)

def visit (h j e : ℕ) : Finset ℕ :=
  (if j = e then {e} else ∅) ∪
  (range 5).biUnion fun d =>
    if enabled h j e d then visit (h-cost d) (j+1) (e+period j*d)
    else ∅
termination_by (h,e-j)
decreasing_by apply smaller; assumption

theorem mem_visit (h j e m : ℕ) :
    m ∈ visit h j e ↔ j = e ∧ m = e ∨
      ∃ d < 5, enabled h j e d ∧ m ∈ visit (h-cost d) (j+1) (e+period j*d) := by
  rw [visit]
  have mem_if (p : Prop) [Decidable p] (S : Finset ℕ) :
      m ∈ (if p then S else ∅) ↔ p ∧ m ∈ S := by split <;> simp_all
  simp only [mem_union,mem_if,mem_singleton,mem_biUnion,mem_range]

theorem stride_at (hj : 0 < j) (e d : ℕ) :
    byStride j e d = digit (R (j+1) (e+period j*d)) j := by
  rw [byStride_eq]
  cases j
  · omega
  rfl

theorem child_node (hj : 0 < j) (hn : Node N j e) (hd : d < 5)
    (ok : enabled h j e d) :
    Node (e+period j*d) (j+1) (e+period j*d) := by
  have hp : Node (e+period j*d) j e := ⟨hn.range,Nat.le_add_right _ _,hn.good⟩
  exact (hp.lift hj hd).mpr ⟨(stride_at hj e d) ▸ ok.2.2,le_rfl⟩

theorem mod_eq (hr : e < period j)
    (hc : m % period (j+1) = e+period j*d) : m % period j = e := by
  rw [← Nat.mod_mod_of_dvd _ (P_mono (Nat.le_succ j)),hc,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr]

theorem self (hj : 0 < j) (hn : Node N j e) (he : j = e) : admissible (2^e) := by
  subst j
  have hh := hn.good
  rw [self_ending hj] at hh
  exact (low_iff (Nat.pow_lt_pow_left (by decide) hj.ne')).mp hh

theorem next_choice (hj : 0 < j) (hn : Node N j e)
    (hc : m % period j = e) (hm : j < m) (hg : admissible (2^m))
    (hw : weightFive (m/4) ≤ weightFive (e/4)+h) :
    ∃ d < 5, enabled h j e d ∧ m % period (j+1) = e+period j*d := by
  let z := m % period (j+1)
  have hz : z < period (j+1) := Nat.mod_lt _ (P_pos _)
  have hp : Node m (j+1) z := by
    refine ⟨hz,Nat.mod_le _ _,?_⟩
    rw [← R_of_congr (Nat.succ_pos j) hm (Nat.mod_modEq _ _).symm]
    exact (show passesLow (j+1) (2^m) from fun i _ => hg i).congr (Nat.mod_modEq _ _).symm
  let d := z / period j
  have hd : d < 5 := by
    rw [P_next hj,mul_comm] at hz
    exact (Nat.div_lt_iff_lt_mul (P_pos _)).mpr hz
  have hz' : z % period j = e := (Nat.mod_mod_of_dvd _ (P_mono (Nat.le_succ j))).trans hc
  have he : z = e+period j*d := by
    exact ((Nat.mod_add_div z (period j)).symm.trans (congrArg (· + period j*d) hz'))
  refine ⟨d,hd,⟨?_,?_,?_⟩,he⟩
  · have hh : weightFive (z/4) ≤ weightFive (e/4)+h :=
      (Table.weight_parent (j+1) m).trans hw
    rw [he,Table.weight_child hn.range hd] at hh
    exact Nat.le_of_add_le_add_left hh
  · intro hd0
    have hh := height (Nat.succ_pos j) hp
    simpa [he,hd0] using hh
  rw [stride_at hj,← he]
  exact hp.good _ (Nat.lt_succ_self _)

/-- Every branch, at arbitrary finite depth, has exactly the intended solutions. -/
theorem visit_spec (h j e : ℕ) {N : ℕ} (hj : 0 < j) (hn : Node N j e) (m : ℕ) :
    m ∈ visit h j e ↔ m % period j = e ∧ admissible (2^m) ∧
      weightFive (m/4) ≤ weightFive (e/4)+h := by
  rw [mem_visit]
  constructor
  · rintro (⟨he,rfl⟩|⟨d,hd,ok,hm⟩)
    · exact ⟨Nat.mod_eq_of_lt hn.range,self hj hn he,Nat.le_add_right _ _⟩
    obtain ⟨hc,hg,hw⟩ :=
      (visit_spec _ _ _ (Nat.succ_pos j) (child_node hj hn hd ok) m).mp hm
    refine ⟨mod_eq hn.range hc,hg,?_⟩
    rw [Table.weight_child hn.range hd] at hw
    change weightFive (m/4) ≤ weightFive (e/4)+cost d+(h-cost d) at hw
    have := ok.1
    omega
  rintro ⟨hc,hg,hw⟩
  have h₀ : j ≤ e := height hj hn
  have h₁ : e ≤ m := hc ▸ Nat.mod_le _ _
  rcases (h₀.trans h₁).eq_or_lt with he|hm
  · exact .inl ⟨by omega,by omega⟩
  obtain ⟨d,hd,ok,he⟩ := next_choice hj hn hc hm hg hw
  refine .inr ⟨d,hd,ok,(visit_spec _ _ _ (Nat.succ_pos j) (child_node hj hn hd ok) m).mpr
    ⟨he,hg,?_⟩⟩
  rw [Table.weight_child hn.range hd]
  change weightFive (m/4) ≤ weightFive (e/4)+cost d+(h-cost d)
  omega
termination_by (h,e-j)
decreasing_by all_goals exact smaller ok

def answers (H : ℕ) := visit H 1 1 ∪ visit H 1 2

/-- The termination argument and the correctness proof do not depend on
an externally supplied exponent cutoff or on a limit on decimal length. -/
theorem answers_spec (H m : ℕ) :
    m ∈ answers H ↔ 0 < m ∧ weightFive (m/4) ≤ H ∧ admissible (2^m) := by
  obtain ⟨hl,hr⟩ := first_nodes (le_refl 2)
  rw [answers,mem_union,visit_spec _ _ _ (by decide) hl,visit_spec _ _ _ (by decide) hr,
    show period 1 = 4 by decide,show weightFive 0 = 0 by decide,zero_add]
  constructor
  · rintro (⟨he,hg,hw⟩|⟨he,hg,hw⟩) <;> exact ⟨by omega,hw,hg⟩
  rintro ⟨hm,hw,hg⟩
  exact (units hm hg).imp (fun he => ⟨he,hg,hw⟩) (fun he => ⟨he,hg,hw⟩)

theorem example_branch : R 2 1 = 52 ∧ byStride 1 1 0 = 5 ∧
    nextExp 1 1 1 = 5 ∧ R 2 5 = 32 ∧ byStride 1 1 1 = 3 := by
  rw [byStride_eq,byStride_eq]
  decide

theorem cap_succ (e h : ℕ) :
    cap e (h+1) = cap e h + 16 * 5^(cap e h-1) := by
  induction h generalizing e with
  | zero => rfl
  | succ h ih =>
    exact ih (e + 16 * 5^(e-1))

/-- The effective bound controls even a visited state that does not
extend to any solution. It bounds the partial exponent and the depth. -/
theorem state_bound (hj : 0 < j) (hn : Node N j e) (hw : weightFive (e/4) ≤ h) :
    j ≤ e ∧ e ≤ cap 2 h := by
  refine ⟨height hj hn,?_⟩
  induction j generalizing e h with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · have h₀ := hn.first
      exact le_trans (by omega : e ≤ 2) (le_cap _ _)
    let z := e % period j
    let d := e / period j
    have hz : Node N j z := hn.parent hj' (Nat.le_succ j)
    have hd : d < 5 := by
      have hh := hn.range
      rw [P_next hj',mul_comm] at hh
      exact (Nat.div_lt_iff_lt_mul (P_pos _)).mpr hh
    have he : z + period j*d = e := Nat.mod_add_div _ _
    have hs := Table.weight_child hz.range hd
    rw [he] at hs
    by_cases h₀ : d = 0
    · have := ih hj' hz (h := h) (by omega)
      rw [h₀,mul_zero,add_zero] at he
      exact he ▸ this
    rw [if_neg h₀] at hs
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have h₁ := ih hj' hz (h := k) (by omega)
    have hh := height hj' hz
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 5)
      (Nat.sub_le_sub_right (hh.trans h₁) 1)
    rw [← he,cap_succ]
    apply Nat.add_le_add h₁
    calc
      _ ≤ 4*5^(cap 2 k-1)*4 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h₂) (by omega)
      _ = _ := by ring

end EvenPowerDigits.Search.AnyWeight
