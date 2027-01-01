module

public import CountingV3.ProjectedModes

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s : ℕ}

def K (k : ℕ) (h : R5 s) := ‖peak s (width k) h.val‖^2 / (width k:ℝ)
def band (k : ℕ) := (Ioo (-((5:ℤ)^k)) ((5:ℤ)^k)).erase 0
def pairs (k : ℕ) (m : ℤ) := (range (width k) ×ˢ range (width k)).filter
  (fun t => (t.1:ℤ)-t.2 = m)
def coef (k : ℕ) (m : ℤ) := ((pairs k m).card:ℝ) / width k

theorem coef_range (k : ℕ) (m : ℤ) : 0 ≤ coef k m ∧ coef k m ≤ 1 := by
  have hw : 0 < width k := by unfold width; positivity
  have hh : (pairs k m).card ≤ (range (width k)).card := by
    refine card_le_card_of_injOn Prod.fst (fun a ha => (mem_product.mp (mem_filter.mp ha).1).1) ?_
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ h₃
    have e₁ := (mem_filter.mp h₁).2
    have e₂ := (mem_filter.mp h₂).2
    simp only [Prod.mk.injEq] at *
    omega
  rw [card_range] at hh
  exact ⟨by unfold coef; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hh)⟩

theorem band_eq (k : ℕ) (h : R5 s) :
    (↑(K k h - 1):ℂ) = ∑ m ∈ band k, (coef k m:ℂ)*char5 (h*(m:R5 s)) := by
  let t := range (width k) ×ˢ range (width k)
  let d (w : ℕ × ℕ) : ℤ := (w.1:ℤ)-w.2
  let g (m : ℤ) := char5 (h*(m:R5 s))
  have he : (↑(‖peak s (width k) h.val‖^2):ℂ) = ∑ w ∈ t, g (d w) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,peak,map_sum,sum_mul,sum_product]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← char_cast,← char_cast,char_conj,← char_add]
    unfold g d
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    ring
  have hz : pairs k 0 = (range (width k)).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp [pairs,sub_eq_zero]
    grind
  have hb (w) (hw : w ∈ t) : d w ∈ Ioo (-((5:ℤ)^k)) ((5:ℤ)^k) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 5) (show k-2 ≤ k by omega)
    have h₁ := mem_range.mp (mem_product.mp hw).1
    have h₂ := mem_range.mp (mem_product.mp hw).2
    rw [mem_Ioo]
    unfold d
    have hs : (width k:ℤ) ≤ (5:ℤ)^k := by exact_mod_cast hh
    omega
  have h₀ : (0:ℤ) ∈ Ioo (-((5:ℤ)^k)) ((5:ℤ)^k) := mem_Ioo.mpr ⟨by simp,by positivity⟩
  have hw : 0 < width k := by unfold width; positivity
  rw [Complex.ofReal_sub,K,Complex.ofReal_div,he,← sum_fiberwise_of_maps_to hb,
    ← add_sum_erase _ _ h₀,add_div]
  have hu : ∑ w ∈ pairs k 0, g (d w) = (width k:ℂ) := by
    rw [hz,sum_image (by intro a _ b _ he; exact (Prod.mk.inj he).1)]
    simp [d,g,char5,chi]
  change ((∑ w ∈ pairs k 0, g (d w)) / _ + _ - _) = _
  rw [hu,Complex.ofReal_natCast,Complex.ofReal_one,div_self (by exact_mod_cast hw.ne'),
    add_sub_cancel_left,sum_div]
  refine sum_congr rfl fun m _ => ?_
  have hh : (∑ w ∈ pairs k m, g (d w)) = (pairs k m).card * g m := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun w hw => congrArg g (mem_filter.mp hw).2
  change (∑ w ∈ pairs k m, g (d w)) / _ = _
  rw [hh,coef,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]

end
end CountingV3.Projected
