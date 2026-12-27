module

public import CountingV3.Transfer

@[expose] public section


/-! Section 3. Multiplication by h has fibres of size at most gcd(5^s,h).
The geometric bound sums their 1/q powers without an extra logarithm. -/
namespace CountingV3
noncomputable section
open Real Finset
open scoped Classical

def mult (s h : ℕ) := (5^s : ℕ).gcd h

def freq (s h W : ℕ) (u : Units5 s) : ZMod (5^s) :=
  u.val * h * (W : ZMod (5^s))⁻¹

theorem freq_count (s h W : ℕ) (hW : ¬ 5 ∣ W) (ξ : ZMod (5^s)) :
    (univ.filter fun u => freq s h W u = ξ).card ≤ mult s h := by
  let d := mult s h
  let n := 5^s / d
  have hd : d ∣ 5^s := Nat.gcd_dvd_left _ _
  have hn : n*d = 5^s := Nat.div_mul_cancel hd
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_mul] at hn
    exact (by positivity : 0 < (5:ℕ)^s).ne hn
  have hunit := (ZMod.isUnit_iff_coprime W (5^s)).mpr
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr hW).symm.pow_right _)
  have he (u : Units5 s) : freq s h W u * W = u.val * h := by
    rw [freq,mul_assoc,mul_comm _ (W : ZMod (5^s)),ZMod.mul_inv_of_unit _ hunit,mul_one]
  rw [← card_range (mult s h)]
  apply card_le_card_of_injOn (fun u : Units5 s => u.val.val / n)
  · intro u _
    change u.val.val / n ∈ range d
    rw [mem_range,Nat.div_lt_iff_lt_mul hn',mul_comm,hn]
    exact u.val.val_lt
  intro u hu v hv hdiv
  have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  have eq' : u.val.val * h ≡ v.val.val * h [MOD 5^s] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← he,← he,eq]
  have hmod : u.val.val % n = v.val.val % n := eq'.cancel_right_div_gcd (by positivity)
  change u.val.val / n = v.val.val / n at hdiv
  apply Units.ext
  apply ZMod.val_injective
  exact (Nat.mod_add_div _ n).symm.trans (by rw [hmod,hdiv,Nat.mod_add_div])

theorem restrict_moment (s h W : ℕ) (hW : ¬ 5 ∣ W) (g : ZMod (5^s) → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    (∑ u, g (freq s h W u)) ≤ (mult s h:ℝ) * ∑ i, g i := by
  rw [← sum_fiberwise univ (freq s h W),mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ = ∑ _u ∈ univ.filter (fun u => freq s h W u = i), g i :=
      sum_congr rfl fun u hu => congrArg g (mem_filter.mp hu).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (freq_count s h W hW i)) (hg i)

def cost (s h : ℕ) : ℝ := (mult s h : ℝ)^(1/q)
def ratio : ℝ := (5:ℝ)^(1/q)
def series : ℝ := 5 / (5 - ratio)

theorem ratio_lt : ratio < 5 := by
  unfold ratio
  exact Real.rpow_lt_self_of_one_lt (by norm_num) (by norm_num [q])

theorem series_pos : 0 < series := div_pos (by norm_num) (sub_pos.mpr ratio_lt)

theorem multiples (s l : ℕ) :
    (∑ h ∈ (Ico 1 (5^(l+1))).filter (fun h : ℕ => 5 ∣ h), cost (s+1) h) =
      ratio * ∑ i ∈ Ico 1 (5^l), cost s i := by
  rw [mul_sum]
  symm
  refine sum_bij (fun i _ => 5*i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_filter,mem_Ico,pow_succ']
    exact ⟨by omega,dvd_mul_right _ _⟩
  · intro i _ j _ h
    omega
  · intro h hh
    obtain ⟨hi,i,rfl⟩ := mem_filter.mp hh
    rw [mem_Ico,pow_succ'] at hi
    exact ⟨i,mem_Ico.mpr (by omega),rfl⟩
  · intro i _
    rw [cost,cost,mult,mult,pow_succ',Nat.gcd_mul_left,Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity),Nat.cast_ofNat,ratio]

theorem cost_sum (s l : ℕ) (h : l ≤ s) :
    (∑ i ∈ Ico 1 (5^l), cost s i) ≤ series * 5^l := by
  induction l generalizing s with
  | zero => simpa using series_pos.le
  | succ l ih =>
    cases s with
    | zero => omega
    | succ s =>
      have hr : 0 < ratio := by unfold ratio; positivity
      have hs : series * (5-ratio) = 5 := div_mul_cancel₀ _ (sub_pos.mpr ratio_lt).ne'
      rw [← sum_filter_add_sum_filter_not (s := Ico 1 (5^(l+1))) (fun i => 5 ∣ i),multiples]
      have h₂ : (∑ i ∈ (Ico 1 (5^(l+1))).filter (fun i : ℕ => ¬ 5 ∣ i), cost (s+1) i)
          ≤ (5:ℝ)^(l+1) := by
        calc
          _ ≤ ∑ _i ∈ Ico 1 (5^(l+1) : ℕ), (1:ℝ) := by
            refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_)
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; norm_num))
            intro i hi
            have hi' := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
              (mem_filter.mp hi).2
            simp [cost,mult,(hi'.pow_left (s+1)).gcd_eq_one]
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
            exact_mod_cast Nat.sub_le (5^(l+1)) 1
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih s (by omega)) hr.le) h₂).trans ?_
      rw [pow_succ]
      linarith only [congrArg (fun z : ℝ => z * 5^l) hs]

end
end CountingV3
