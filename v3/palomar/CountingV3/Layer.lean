module

public import CountingV3.ShapeRow

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n i r h : ℕ}

def Layer (F : R5 (i+h) → ℝ) (M : R5 i → ℝ) (P : (R5 h → ℝ) → Prop) :=
  ∀ z : R5 (i+h), ∃ (l : ℕ) (w : Fin l → ℝ) (G : Fin l → R5 h → ℝ),
    (∀ t, 0 ≤ w t) ∧ (∑ t, w t) ≤ M (lo i z) ∧
    (∀ q : R5 h, F (z+10^i*(q.val:R5 (i+h))) ≤ ∑ t, w t * G t q) ∧
    (∀ t x, 0 ≤ G t x) ∧ ∀ t, P (G t)

theorem layer_mono {F : R5 (i+h) → ℝ} {M : R5 i → ℝ}
    {P Q : (R5 h → ℝ) → Prop} (hl : Layer F M P) (h : ∀ G, P G → Q G) :
    Layer F M Q := by
  intro z
  obtain ⟨l,w,G,hw,hm,hq,hg,hP⟩ := hl z
  exact ⟨l,w,G,hw,hm,hq,hg,fun t => h _ (hP t)⟩

theorem fiber_real (i r : ℕ) (c : ℤ) :
    ∃ U : ℕ → ℤ, ∀ g : ℕ → ℝ, ∑ v ∈ fiber (i+r) c, g v =
      ∑ v ∈ fiber i c, ∑ w ∈ fiber r (U v), g (v+10^i*w) := by
  obtain ⟨U,hU⟩ := fiber_split i r c
  refine ⟨U,fun g => Complex.ofReal_injective ?_⟩
  simp only [Complex.ofReal_sum]
  exact hU _

theorem branches {α : Type} (s : Finset α) (f : R5 r → R5 h → ℝ)
    (g : α → R5 r → R5 h → ℝ) (d : α → ℝ) {D : ℝ} (hd : ∀ v, 0 ≤ d v)
    (hc : ∑ v ∈ s, d v ≤ D)
    (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ ∑ v ∈ s, g v a b)
    (he : ∀ v, Expands (g v) (d v)) : Expands f D := by
  let e := (Fintype.equivFin ↥s).symm
  have hh (p : α → ℝ) : ∑ j, p (e j) = ∑ v ∈ s, p v := by
    exact (e.sum_comp (fun j => p j.val)).trans (s.sum_attach p)
  refine Expands.sum f (fun j => g (e j)) (fun _ => 1) (fun j => d (e j)) D
    (fun _ => zero_le_one) (fun _ => hd _) (fun a b => ⟨(hf a b).1,?_⟩) ?_ (fun _ => he _)
  · simpa only [one_mul,hh (fun v => g v a b)] using
      ((hf a b).2.trans (hh (fun v => g v a b)).symm.le)
  · simp only [one_mul,hh]; exact hc

theorem enlarge {f : R5 r → R5 h → ℝ} (hf : ∀ a b, 0 ≤ f a b) {d D : ℝ}
    (hd : 0 ≤ d) (he : Expands f d) (hc : d ≤ D) : Expands f D :=
  branches ({0} : Finset ℕ) f (fun _ => f) (fun _ => d) (fun _ => hd)
    (by simpa using hc) (fun a b => ⟨hf a b,by simp⟩) (fun _ => he)

end
end CountingV3.Projected.Shape
