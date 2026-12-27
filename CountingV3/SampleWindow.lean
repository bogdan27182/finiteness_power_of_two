module

public import CountingV3.SampleDFT

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {N K : ℕ} [NeZero N]
def kernelSum (K : ℕ) (p : ℕ → ℂ) (ξ : ZMod N) :=
  ∑ j ∈ range K, p j * ch (-((j:ZMod N)*ξ))

theorem window (hk : K ≤ N) (p : ℕ → ℂ) {B : ℝ} (hb : ∀ i < K, ‖p i‖ ≤ B) :
    ∑ ξ : ZMod N, ‖kernelSum K p ξ‖^2 ≤ K*B^2*N := by
  have he : Set.InjOn (fun i : ℕ => -(i:ZMod N)) ↑(range K) := by
    intro i hi j hj h
    exact ((ZMod.natCast_eq_natCast_iff ..).mp (neg_inj.mp h)).eq_of_lt_of_lt
      ((mem_range.mp hi).trans_le hk) ((mem_range.mp hj).trans_le hk)
  have hh := parseval (range K) _ he p
  simp only [neg_mul] at hh
  unfold kernelSum
  rw [hh]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [card_range,nsmul_eq_mul] using sum_le_card_nsmul (range K)
    (fun j => ‖p j‖^2) (B^2) (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hb i (mem_range.mp hi)) _)

theorem telescope (K : ℕ) (g : ℕ → ℂ) :
    (K:ℂ)*g 0 = ∑ j ∈ range K, (g j + (K-(j:ℂ)-1)*(g j-g (j+1))) := by
  have he (j : ℕ) : g j + (K-(j:ℂ)-1)*(g j-g (j+1)) =
      (K-(j:ℂ))*g j - (K-↑(j+1:ℕ))*g (j+1) := by push_cast; ring
  simp_rw [he]
  rw [sum_range_sub' (fun j => (K-(j:ℂ))*g j)]
  simp

def diff (f : ZMod N → ℂ) (a : ZMod N) := f a-f (1+a)
def ramp (K j : ℕ) : ℂ := K-(j:ℂ)-1

theorem smooth (K : ℕ) (f : ZMod N → ℂ) (ξ : ZMod N) :
    (K:ℂ)*dft f ξ = kernelSum K (fun _ => 1) ξ * dft f ξ +
      kernelSum K (ramp K) ξ * dft (diff f) ξ := by
  let g (j : ℕ) := dft (fun a => f ((j:ZMod N)+a)) ξ
  have h₀ : g 0 = dft f ξ := by simp [g]
  have he (j : ℕ) : g j-g (j+1) = dft (fun a => diff f ((j:ZMod N)+a)) ξ := by
    unfold g
    simp only [diff,Nat.cast_add,Nat.cast_one,sub,add_assoc,add_left_comm (1:ZMod N)]
  have hh := telescope K g
  rw [h₀] at hh
  rw [hh,kernelSum,kernelSum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [he,shift]
  unfold g ramp
  rw [shift]
  ring

theorem dft_bound {f : ZMod N → ℂ} {B : ℝ} (hb : ∀ a, ‖f a‖ ≤ B) :
    ∑ ξ, ‖dft f ξ‖^2 ≤ B^2 := by
  have := npos (N := N)
  rw [energy,div_le_iff₀ this,mul_comm]
  simpa [nsmul_eq_mul,ZMod.card] using sum_le_card_nsmul univ
    (fun j => ‖f j‖^2) (B^2) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) _)

end
end CountingV3.Projected.Sample
