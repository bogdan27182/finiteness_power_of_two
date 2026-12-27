module

public import CountingV3.FirstArc
public import CountingV3.SecondArc
public import CountingV3.Deform

@[expose] public section


/-! The boundary rates imply the fixed-carry transform estimate.
Rotating by all grid angles visits each angular cell exactly once. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset EvenPowerDigits
open scoped Classical
set_option maxHeartbeats 1500000

def angular (n : ℕ) (j : Fin n) (t : ℝ) := e ((j.val+t)/n)
def rotation (n : ℕ) (j : Fin n) := e ((j.val:ℝ)/n)

theorem cells {n : ℕ} (hn : 0 < n) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ (σ : Equiv.Perm (Fin n)) (t : ℝ), t ∈ Set.Ico (0:ℝ) 1 ∧
      ∀ j, rotation n j * z = angular n (σ j) t := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨θ,rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  let x := θ/(2*π)
  have he : Complex.exp (↑θ*Complex.I) = e x := by
    unfold e x
    rw [mul_div_cancel₀ _ (by positivity)]
  let y := (n:ℝ) * Int.fract x
  let k := ⌊y⌋₊
  have hy : 0 ≤ y := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hk' : k < n := (Nat.floor_lt hy).mpr (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))
  let a : Fin n := ⟨k,hk'⟩
  refine ⟨Equiv.addRight a,y-k,⟨sub_nonneg.mpr (Nat.floor_le hy),by
    linarith only [show y < (k:ℝ)+1 from Nat.lt_floor_add_one _]⟩,fun j => ?_⟩
  let d := (j.val+k)/n
  have hh : ((j+a).val:ℝ) + n*d = j.val + (k:ℝ) := by
    rw [Fin.val_add]
    exact_mod_cast Nat.mod_add_div (j.val+k) n
  have hx : y + n*(⌊x⌋:ℝ) = n*x := by
    unfold y
    rw [← mul_add,Int.fract_add_floor]
  rw [he,rotation,← e_add,angular,Equiv.coe_addRight]
  have h : (j.val:ℝ)/n + x = ((j+a).val+(y-k))/n + ↑((d:ℤ)+⌊x⌋) := by
    push_cast
    field_simp
    linear_combination -hx - hh
  rw [h,e_add,e_int,mul_one]

def ArcTest (w : ℕ → ℂ) (p β : ℝ) : Prop :=
  (p = 1 ∧ ∃ f, FirstTest w β f) ∨ (p = 2 ∧ FourierTest w β 19)

theorem arc_sum {w : ℕ → ℂ} {p β : ℝ} (hb : 0 < β) (h : ArcTest w p β)
    (s : ℕ) (c : ℤ) :
    ∑ i, (‖sample w s c i‖ / β^s)^p ≤ (2:ℝ)^19 * 5^s := by
  rcases h with ⟨rfl,f,hf⟩|⟨rfl,ht⟩
  · simp only [Real.rpow_one]
    rw [← sum_div,div_le_iff₀ (by positivity)]
    exact (first_arc hb hf s c).trans (by gcongr; norm_num)
  · simp only [Real.rpow_two,div_pow]
    rw [← sum_div,div_le_iff₀ (by positivity)]
    exact second_arc (renewal_of_fourier ht) s c

def BoundaryRates (ρ : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (p β : Fin n → ℝ),
    (∀ i, 0 < p i) ∧ (∀ i, 0 < β i) ∧ (∑ i, q/n / p i) = 1 ∧
      (∏ i, β i) ≤ ρ^n ∧ ∀ i t, t ∈ Set.Ico (0:ℝ) 1 →
        ArcTest (deform (angular n i t)) (p i) (β i)

theorem transform_bound {ρ : ℝ} (hr : 0 < ρ) (h : BoundaryRates ρ) : TransformBound ρ := by
  obtain ⟨n,hn,p,β,hp,hβ,hs,hb,ht⟩ := h
  refine ⟨((2:ℝ)^19)^(1/q),by positivity,fun s c => ?_⟩
  have h₀ : 0 < q := by norm_num [q]
  have hm : 0 ≤ (2:ℝ)^19*5^s := by positivity
  let V := fun i z => sample (deform z) s (c+offset s) i
  have h₁ : ∑ i, ‖V i 0‖^q ≤ 2^19 * 5^s * (ρ^s)^q := by
    refine rotated hn (rotation n) V (sample_analytic s (c+offset s)) hm (pow_pos hr s) ?_
    intro z hz
    obtain ⟨σ,t,ht',he⟩ := cells hn z hz
    refine ⟨fun j => p (σ j), fun j => (β (σ j))^s,fun j => hp _,fun j => pow_pos (hβ _) _,
      (Equiv.sum_comp σ (fun j => q/n/p j)).trans hs,?_,fun j => ?_⟩
    · rw [prod_pow,Equiv.prod_comp σ β,← pow_mul,mul_comm s n,pow_mul]
      exact pow_le_pow_left₀ (prod_pos fun j _ => hβ j).le hb s
    · unfold V
      rw [he]
      exact arc_sum (hβ _) (ht _ _ ht') s _
  simp only [V,sample_zero] at h₁
  rw [lp]
  refine (Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ 1/q)).trans ?_
  rw [Real.mul_rpow hm (by positivity),Real.mul_rpow (by positivity) (by positivity),one_div,
    Real.rpow_rpow_inv (by positivity) h₀.ne',mul_comm (((2:ℝ)^19)^q⁻¹)]

end
end CountingV3.Disc
