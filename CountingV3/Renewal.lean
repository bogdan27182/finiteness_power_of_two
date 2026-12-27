module

public import CountingV3.Weighted

@[expose] public section


/-! Second arc. Compare two consecutive carry masses at a fixed depth.
The same nonnegative operator acts on both masses, so the comparison
propagates without repeating the numerical test. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1300000

def low (c : ℤ) := (range 10).filter fun d : ℕ => (2:ℤ) ∣ d-c

theorem mass_step (w : ℕ → ℝ) (N : ℕ) (c : ℤ) :
    ∃ U : ℕ → ℤ, ∀ s ≤ N,
      mass w (s+1) c = ∑ d ∈ low c, w d * mass w s (U d) := by
  have hc : IsCoprime ((2:ℤ)^N) 5 :=
    (show IsCoprime (2:ℤ) 5 from ⟨-2,1,by norm_num⟩).pow_left
  obtain ⟨a,b,hab⟩ := hc
  let U := fun d : ℕ => -b * ((d-c)/2)
  refine ⟨U,fun s hs => ?_⟩
  have hd : (2:ℤ)^s ∣ 2^N := pow_dvd_pow _ hs
  obtain ⟨r,hr⟩ := hd
  have he (d n : ℕ) : (2:ℤ)^(s+1) ∣ ↑(d+10*n:ℕ)-c ↔
      (2:ℤ) ∣ d-c ∧ (2:ℤ)^s ∣ n-U d := by
    by_cases h : (2:ℤ) ∣ d-c
    · rw [and_iff_right h]
      obtain ⟨k,hk⟩ := h
      unfold U
      push_cast
      rw [add_sub_right_comm,hk,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),
        pow_succ',show 2*k+10*(n:ℤ) = 2*(k+5*n) by ring,mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)]
      rw [hr] at hab
      constructor
      · rintro ⟨u,hu⟩
        refine ⟨b*u + a*r*n,?_⟩
        linear_combination b*hu - (n:ℤ)*hab
      · rintro ⟨u,hu⟩
        refine ⟨5*u + a*r*k,?_⟩
        linear_combination 5*hu - k*hab
    · simp only [h,false_and,iff_false]
      intro h'
      have h₂ := (dvd_pow_self (2:ℤ) (by omega : s+1 ≠ 0)).trans h'
      push_cast at h₂
      omega
  rw [mass,box,sum_filter,pow_succ' (10:ℕ),split_range _ _ (by decide),low,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp_rw [he,coeff_low w (mem_range.mp hd)]
  by_cases h : (2:ℤ) ∣ d-c <;> simp [h,mass,box,sum_filter,mul_sum]

theorem mass_zero (w : ℕ → ℝ) (c : ℤ) : mass w 0 c = 1 := by
  simp [mass,box,coeff]

theorem carry_compare {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d) {k : ℕ} {a b : ℝ}
    (ht : ∀ c, mass w (k+1) c ≤ a * mass w k c + b)
    (i : ℕ) (c : ℤ) :
    mass w (k+i+1) c ≤ a * mass w (k+i) c + b * mass w i c := by
  induction i generalizing c with
  | zero => simpa [mass_zero] using ht c
  | succ i ih =>
    obtain ⟨U,hU⟩ := mass_step w (k+i+1) c
    rw [← add_assoc,hU _ le_rfl,hU (k+i) (by omega),hU i (by omega),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    exact (mul_le_mul_of_nonneg_left (ih (U d)) (hw d)).trans (le_of_eq (by ring))

def total (w : ℕ → ℝ) := ∑ d ∈ range 10, w d

theorem mass_crude {w : ℕ → ℝ} (hw : ∀ d, 0 ≤ w d) (s : ℕ) (c : ℤ) :
    mass w s c ≤ (total w)^s := by
  have ht : 0 ≤ total w := sum_nonneg fun d _ => hw d
  induction s generalizing c with
  | zero => rw [mass_zero,pow_zero]
  | succ s ih =>
    obtain ⟨U,hU⟩ := mass_step w s c
    rw [hU _ le_rfl,pow_succ']
    refine (sum_le_sum (s := low c) fun d _ => mul_le_mul_of_nonneg_left (ih (U d)) (hw d)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ => hw d) (pow_nonneg ht _)

def SecondTest (w : ℕ → ℂ) (β : ℝ) (k : ℕ) : Prop :=
  let a := total (sq w) / 2
  a ≤ β^2 ∧ ∀ c : ℤ, mass (sq w) (k+1) c ≤
    a * mass (sq w) k c + (β^2-a) * (β^2)^k

theorem mass_rate {w : ℕ → ℂ} {β : ℝ} {k : ℕ} (ht : SecondTest w β k)
    (s : ℕ) (c : ℤ) : mass (sq w) s c ≤ 2^k * (β^2)^s := by
  let a := total (sq w) / 2
  have hw (d : ℕ) : 0 ≤ sq w d := sq_nonneg _
  have hn : 0 ≤ total (sq w) := sum_nonneg fun d _ => hw d
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ β^2 := ht.1
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases le_or_gt s k with h|h
    · refine (mass_crude hw s c).trans ?_
      calc
        _ ≤ (2 * β^2)^s := pow_le_pow_left₀ hn (by unfold a at hb; linarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ s by omega)
    rw [show s = k+i+1 by omega]
    refine (carry_compare hw ht.2 i c).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (k+i) (by omega)) ha)
      (mul_le_mul_of_nonneg_left (ih i (by omega)) (mul_nonneg (sub_nonneg.mpr hb)
        (pow_nonneg (sq_nonneg β) k)))).trans ?_
    rw [pow_succ,pow_add]
    exact le_of_eq (by unfold a; ring)

theorem second_arc {w : ℕ → ℂ} {β : ℝ} {k : ℕ} (ht : SecondTest w β k)
    (s : ℕ) (c : ℤ) :
    (∑ i, ‖sample w s c i‖ ^ 2) ≤ 2^k * 5^s * (β^s)^2 := by
  rw [weighted_parseval]
  refine (mul_le_mul_of_nonneg_left (mass_rate ht s c) (by positivity : 0 ≤ (5:ℝ)^s)).trans ?_
  rw [← pow_mul,← pow_mul,mul_comm 2 s]
  exact le_of_eq (by ring)

end
end CountingV3.Disc
