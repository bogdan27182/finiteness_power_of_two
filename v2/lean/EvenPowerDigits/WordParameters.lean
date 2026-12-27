import EvenPowerDigits.Phase

/-! The quotient parametrization of the word sum in Section 3. -/

namespace EvenPowerDigits

open Finset

def Y (w v : ℕ) : Finset ℕ :=
  (range (5^w)).filter fun y => v+2^w*y ∈ words w

noncomputable def Wsum (w v : ℕ) (A B : ℤ) (q : ℕ) : ℂ :=
  ∑ y ∈ Y w v, chi q (A*(y:ℤ)^2) * chi w (B*y)

theorem Y_sum {w v : ℕ} (hv : v < 2^w) (g : ℕ → ℂ) :
    ∑ y ∈ Y w v, g y = ∑ X ∈ fiber w v, g (X/2^w) := by
  have he (y : ℕ) : (v+2^w*y)/2^w = y :=
    ((Nat.div_mod_unique (by positivity)).mpr ⟨rfl,hv⟩).1
  refine sum_bij' (fun y _ => v+2^w*y) (fun X _ => X/2^w) ?_ ?_ (fun y _ => he y) ?_
    (fun y _ => congrArg g (he y).symm)
  · intro y hy
    refine mem_filter.mpr ⟨(mem_filter.mp hy).2,?_⟩
    push_cast
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  · intro X hX
    obtain ⟨hx,h2⟩ := mem_filter.mp hX
    have hu : X < 10^w := mem_range.mp (mem_filter.mp hx).1
    have hc : v ≡ X [MOD 2^w] := Nat.modEq_of_dvd (by push_cast; exact h2)
    have hx' : X%2^w = v := Eq.trans hc.symm (Nat.mod_eq_of_lt hv)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← mul_pow]
      exact hu
    · rwa [← hx',Nat.mod_add_div]
  · intro X hX
    have h2 := (mem_filter.mp hX).2
    have hc : v ≡ X [MOD 2^w] := Nat.modEq_of_dvd (by push_cast; exact h2)
    have hx' : X%2^w = v := Eq.trans hc.symm (Nat.mod_eq_of_lt hv)
    exact hx' ▸ Nat.mod_add_div X (2^w)

theorem Y_card {w v : ℕ} (hv : v < 2^w) : ((Y w v).card : ℤ) = f w v := by
  have h := Y_sum hv (fun _ => 1)
  simp at h
  rw [f_eq_card]
  exact_mod_cast h

theorem Wsum_bound_at {Λ g : ℝ} (h : QuadraticAt Λ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      ‖Wsum w v A B q‖ ≤ C * 2.500012^w * Λ^(w-q) * g^(q/2) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun w v hv A B hA q hq hqw => ?_⟩
  obtain ⟨L,hL,hInv⟩ := Lift.inverse (Lift.unit_two w) w (by omega)
  have he (y : ℕ) (hy : y ∈ Y w v) : Lift.param w L v (v+2^w*y) = y := by
    refine ((Lift.param_iff (D := 2^w) (V := v) (X := v+2^w*y)
      (mem_range.mp (mem_filter.mp hy).1) (dvd_refl _) hInv).mp ?_).2.symm
    push_cast
    exact Int.ModEq.refl _
  have hs : Wsum w v A B q =
      ∑ X ∈ fiber w v, chi w (B * Lift.param w L v X) *
        chi q (A*(Lift.param w L v X : ℤ)^2) := by
    rw [Wsum, Y_sum hv]
    apply sum_congr rfl
    intro X hX
    have h2 := (mem_filter.mp hX).2
    have hc : v ≡ X [MOD 2^w] := Nat.modEq_of_dvd (by push_cast; exact h2)
    have hx' : X%2^w = v := Eq.trans hc.symm (Nat.mod_eq_of_lt hv)
    have hx : v+2^w*(X/2^w) = X := hx' ▸ Nat.mod_add_div X (2^w)
    have hy : X/2^w ∈ Y w v := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_,by rw [hx]; exact (mem_filter.mp hX).1⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← mul_pow]
      exact mem_range.mp (mem_filter.mp (mem_filter.mp hX).1).1
    have ht := he _ hy
    rw [hx] at ht
    rw [ht, mul_comm]
  obtain ⟨B',hb⟩ := Lift.completed hqw v L A B
  rw [hs,hb]
  exact h w q hq hqw _ _ B' (Lift.unit_mul hA (Lift.unit_pow hL _))

theorem Wsum_bound {g : ℝ} (h : QuadraticBound g) :
    ∃ C : ℝ, 0 < C ∧ ∀ w v : ℕ, v < 2^w → ∀ A B : ℤ, ¬ 5 ∣ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ w →
      ‖Wsum w v A B q‖ ≤ C * 2.500012^w * (6/5)^(w-q) * g^(q/2) :=
  Wsum_bound_at h

end EvenPowerDigits
