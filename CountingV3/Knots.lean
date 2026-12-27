module

public import CountingV3.Spatial
public import EvenPowerDigits.Cells

@[expose] public section


/-! A linear spline on the spatial mesh. Each interval maps into a
single interval under each of the ten inverse branches. -/
namespace CountingV3.Disc
noncomputable section
open Real Finset
open scoped Classical
set_option maxHeartbeats 1500000

def knot (D i : ℕ) := (i:ℝ)/D
def child (j : ℕ) (x : ℝ) := (x+j)/10
def spline (D : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  let n := ⌊D*x⌋₊
  mix (D*x-n) (f n) (f (n+1))

theorem spline_at {D : ℕ} (hD : 0 < D) (f : ℕ → ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    spline D f ((i+t)/D) = mix t (f i) (f (i+1)) := by
  unfold spline
  rw [mul_div_cancel₀ _ (by positivity)]
  rcases ht.2.eq_or_lt with he|he
  · subst t
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.floor_natCast]
    simp [mix]
  · have hh : ⌊(i:ℝ)+t⌋₊ = i := Nat.floor_eq_iff (by linarith [ht.1,Nat.cast_nonneg (α := ℝ) i]) |>.mpr
      ⟨by linarith [ht.1],by linarith⟩
    simp only [hh,add_sub_cancel_left]

theorem locate {D : ℕ} (hD : 0 < D) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (i : ℕ) (t : ℝ), i < D ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ x = mix t (knot D i) (knot D (i+1)) := by
  obtain ⟨i,hi,hl,hr⟩ := EvenPowerDigits.Moment.locate hD hx
  refine ⟨i,D*x-i,hi,⟨by linarith,by linarith⟩,?_⟩
  unfold mix knot
  push_cast
  field_simp
  ring

theorem spline_bounds {D : ℕ} (hD : 0 < D) {f : ℕ → ℝ}
    (hf : ∀ i ≤ D, (1:ℝ)/20 ≤ f i ∧ f i ≤ 5) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1/20 ≤ spline D f x ∧ spline D f x ≤ 5 := by
  obtain ⟨i,t,hi,ht,rfl⟩ := locate hD x hx
  rw [show mix t (knot D i) (knot D (i+1)) = (i+t)/D by
    unfold knot mix; push_cast; ring,spline_at hD f i ht]
  have hu := sub_nonneg.mpr ht.2
  obtain ⟨h₁,h₂⟩ := hf i hi.le
  obtain ⟨h₃,h₄⟩ := hf (i+1) hi
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₃ ht.1]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hu,mul_le_mul_of_nonneg_left h₄ ht.1]

theorem spline_mix {D : ℕ} (hD : 0 < D) (f : ℕ → ℝ) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    spline D f (mix t (knot D i) (knot D (i+1))) =
      mix t (spline D f (knot D i)) (spline D f (knot D (i+1))) := by
  have he (n : ℕ) : spline D f (knot D n) = f n := by
    simpa [knot,mix] using spline_at hD f n (t := 0) ⟨le_rfl,zero_le_one⟩
  rw [he,he,show mix t (knot D i) (knot D (i+1)) = (i+t)/D by
    unfold knot mix; push_cast; ring,spline_at hD f i ht]

theorem child_mix (j : ℕ) (a b t : ℝ) : child j (mix t a b) = mix t (child j a) (child j b) := by
  unfold child mix
  ring

theorem child_in {j : ℕ} (hj : j ∈ range 10) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    child j x ∈ Set.Icc (0:ℝ) 1 := by
  have hh : (j:ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 from Nat.le_of_lt_succ (mem_range.mp hj))
  unfold child
  constructor <;> linarith [hx.1,hx.2,Nat.cast_nonneg (α := ℝ) j]

theorem spline_child {D : ℕ} (hD : 0 < D) (f : ℕ → ℝ) (i j : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    spline D f (child j (mix t (knot D i) (knot D (i+1)))) =
      mix t (spline D f (child j (knot D i))) (spline D f (child j (knot D (i+1)))) := by
  let k := (i+D*j)/10
  let r := (i+D*j)%10
  have he : (r:ℝ)+10*k = i+(D:ℝ)*j := by exact_mod_cast Nat.mod_add_div (i+D*j) 10
  have hr : (r:ℝ) ≤ 9 := by exact_mod_cast (show r ≤ 9 by unfold r; omega)
  have aux (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      spline D f (child j ((i+v)/D)) = mix ((r+v)/10) (f k) (f (k+1)) := by
    have hh : child j ((i+v)/D) = (k+(r+v)/10)/D := by
      unfold child
      field_simp
      linarith only [he]
    rw [hh]
    exact spline_at hD f k ⟨by linarith [hv.1,Nat.cast_nonneg (α := ℝ) r],by linarith [hv.2]⟩
  have h₀ := aux 0 ⟨le_rfl,zero_le_one⟩
  rw [add_zero] at h₀
  unfold knot
  rw [Nat.cast_add,Nat.cast_one,show mix t (i/D) ((i+1)/D) = (i+t)/D by unfold mix; ring,
    aux t ht,h₀,aux 1 ⟨zero_le_one,le_rfl⟩]
  unfold mix
  ring

end
end CountingV3.Disc
