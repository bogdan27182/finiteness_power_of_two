module

public import CountingV3.SecondGrid

@[expose] public section


/-! Section 3 and Appendix A. All parameters of this certificate concern
one fixed grid on the unit circle. No length, carry or transform enters
the tests. The full circle has twice as many cells as the half-circle
used for reporting the geometric mean. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

def Grid (n : ℕ) (p β : Fin n → ℝ) : Prop :=
  (∀ i, 0 < β i) ∧ (∑ i, q/n / p i) = 1 ∧
  (∏ i, β i) ≤ (1.5379:ℝ)^n ∧
  ∀ i : Fin n, ∃ τ : ℝ,
    let a := (i.val:ℝ)/n
    let b := ((i.val:ℝ)+1)/n
    (p i = 1 ∧ FirstGrid a b τ (β i)) ∨ (p i = 2 ∧ SecondGrid a b τ (β i))

def Certificate : Prop := ∃ p β, Grid 51200 p β

theorem grid_rates {n : ℕ} (hn : 0 < n) {p β : Fin n → ℝ} (h : Grid n p β) :
    BoundaryRates 1.5379 := by
  obtain ⟨hb,hs,hb',hc⟩ := h
  refine ⟨n,hn,p,β,?_,hb,hs,hb',?_⟩
  · intro j
    obtain ⟨τ,hj⟩ := hc j
    rcases hj with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> norm_num
  intro i t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have he : deform (angular n i t) =
      g (mix t ((i.val:ℝ)/n) (((i.val:ℝ)+1)/n)) := by
    unfold angular g mix
    ring_nf
  rw [he]
  obtain ⟨τ,hi⟩ := hc i
  rcases hi with ⟨hp,hf⟩|⟨hp,hf⟩
  · exact Or.inl ⟨hp,first_grid hf ht'⟩
  · exact Or.inr ⟨hp,second_grid hf ht'⟩

theorem of_certificate (h : Certificate) : TransformBound 1.5379 := by
  obtain ⟨p,β,h⟩ := h
  exact transform_bound (by norm_num) (grid_rates (by decide) h)

end
end CountingV3.Disc
