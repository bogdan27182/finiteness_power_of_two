module

public import CountingV3.Levels

@[expose] public section

/-! Conditional expectation on slopes modulo a smaller power of five.
Every residue has exactly 5^k lifts. -/
namespace CountingV3.Completion
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 850000

def down (l k : ℕ) (θ : R5 (l+k)) : R5 l := θ.val

def lifts (l k : ℕ) (a : R5 l) := univ.filter (fun θ => down l k θ = a)

def avg (l k : ℕ) (f : R5 (l+k) → ℝ) (a : R5 l) :=
  (∑ θ ∈ lifts l k a, f θ) / (5:ℝ)^k

theorem lift_card (l k : ℕ) (a : R5 l) : (lifts l k a).card = 5^k := by
  let r (i : ℕ) := a.val + 5^l*i
  let θ (i : ℕ) : R5 (l+k) := r i
  have he (i : ℕ) : r i / 5^l = i ∧ r i % 5^l = a.val :=
    (Nat.div_mod_unique (by positivity)).mpr ⟨rfl,a.val_lt⟩
  have hv (i : ℕ) (hi : i ∈ range (5^k)) : (θ i).val = r i := by
    apply ZMod.val_cast_of_lt
    rw [pow_add,mul_comm,← Nat.div_lt_iff_lt_mul (by positivity : 0 < 5^l),(he i).1]
    exact mem_range.mp hi
  rw [← card_range (5^k)]
  symm
  refine card_bij (fun i _ => θ i) ?_ ?_ ?_
  · intro i hi
    rw [lifts,mem_filter,down,hv i hi]
    refine ⟨mem_univ _,ZMod.val_injective _ ?_⟩
    rw [ZMod.val_natCast,(he i).2]
  · intro i hi j hj h
    have e := congrArg (fun z : R5 (l+k) => z.val / 5^l) h
    simpa only [hv i hi,hv j hj,(he i).1,(he j).1] using e
  · intro x hx
    have hh := congrArg ZMod.val (mem_filter.mp hx).2
    rw [down,ZMod.val_natCast] at hh
    refine ⟨x.val/5^l,mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
      exact x.val_lt
    · unfold θ r
      rw [← hh,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem avg_sum (l k : ℕ) (f : R5 (l+k) → ℝ) (P : Finset (R5 l)) :
    ∑ a ∈ P, avg l k f a =
      (∑ θ, if down l k θ ∈ P then f θ else 0) / (5:ℝ)^k := by
  simp only [avg,lifts,sum_filter,← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun θ _ => ?_
  simp [eq_comm]

theorem avg_add (l k : ℕ) (f g : R5 (l+k) → ℝ) (a : R5 l) :
    avg l k (fun θ => f θ + g θ) a = avg l k f a + avg l k g a := by
  rw [avg,sum_add_distrib,add_div]; rfl

theorem avg_nonneg {l k : ℕ} {f : R5 (l+k) → ℝ} (hf : ∀ i, 0 ≤ f i) (a : R5 l) :
    0 ≤ avg l k f a := div_nonneg (sum_nonneg fun i _ => hf i) (by positivity)

theorem avg_convex {l k : ℕ} {u : ℝ} (hu : 1 ≤ u)
    {f : R5 (l+k) → ℝ} (hf : ∀ i, 0 ≤ f i) (a : R5 l) :
    (avg l k f a)^u ≤ avg l k (fun θ => (f θ)^u) a := by
  have h := (convexOn_rpow hu).map_sum_le (t := lifts l k a)
    (w := fun _ => 1/(5:ℝ)^k) (p := f) (by intros; positivity)
    (by rw [sum_const,lift_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,
        div_self (by positivity)]) (fun i _ => hf i)
  simpa only [smul_eq_mul,← mul_sum,one_div,inv_mul_eq_div,← sum_div,avg] using h

theorem project_moment {l k : ℕ} {u : ℝ} (hu : 1 ≤ u)
    {T : Finset (R5 l)} {f : R5 (l+k) → ℝ}
    (h : Moment (univ.filter fun θ => down l k θ ∈ T) u f) :
    Moment T u (avg l k f) := by
  refine ⟨avg_nonneg h.1,?_⟩
  refine (sum_le_sum (s := T) (fun a _ => avg_convex (k := k) hu h.1 a)).trans ?_
  rw [avg_sum,← sum_filter,div_le_iff₀ (by positivity),← pow_add]
  exact h.2

end
end CountingV3.Completion
