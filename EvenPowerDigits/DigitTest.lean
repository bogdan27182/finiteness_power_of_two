module

public import EvenPowerDigits.Progressions

@[expose] public section


/-! The three-digit arcs and the majorant for the second block, Section 4. -/

namespace EvenPowerDigits

open Finset Filter

def InArcs (x : ℝ) : Prop :=
  ∃ a : ℕ, a < 5 ∧ (a:ℝ)/10 ≤ Int.fract x ∧ Int.fract x ≤ (a:ℝ)/10 + 9/200

private theorem residue_triple (z d : ℤ) (hd : 0 < d)
    (h0 : z / d % 10 < 5) (h1 : z / d / 10 % 10 < 5) (h2 : z / d / 100 % 10 < 5) :
    ∃ a : ℕ, a < 5 ∧ (a:ℤ)*100*d ≤ z % (d*1000) ∧
      z % (d*1000) ≤ ((a:ℤ)*100 + 45)*d := by
  let q := z/d
  let a := (q / 100 % 10).toNat
  have ha : a < 5 := by dsimp [a,q]; omega
  have hlo : (a:ℤ) * 100 ≤ q % 1000 := by dsimp [a,q]; omega
  have hhi : q % 1000 ≤ (a:ℤ) * 100 + 44 := by dsimp [a,q]; omega
  have hr0 := Int.emod_nonneg z hd.ne'
  have hr1 := Int.emod_lt_of_pos z hd
  have he : z % (d*1000) = z % d + d * (q % 1000) := by
    have hz : z = z % d + d * (q % 1000) + d*1000*(q/1000) := by
      rw [add_assoc, mul_assoc d 1000, ← mul_add, Int.emod_add_mul_ediv]
      exact (Int.emod_add_mul_ediv z d).symm
    conv => lhs; lhs; rw [hz]
    rw [Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (add_nonneg hr0 (mul_nonneg hd.le (by omega))) (by
      have hh := mul_le_mul_of_nonneg_left (show q%1000 ≤ 999 by omega) hd.le
      linarith)
  rw [he]
  refine ⟨a, ha, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hlo hd.le]
  · linarith [mul_le_mul_of_nonneg_right hhi hd.le]

theorem triple_arc (z : ℤ) (k : ℕ)
    (h0 : z / 10^k % 10 < 5) (h1 : z / 10^(k+1) % 10 < 5)
    (h2 : z / 10^(k+2) % 10 < 5) :
    InArcs ((z:ℝ) / 10^(k+3)) := by
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)] at h1
  rw [pow_add, show (10:ℤ)^2 = 100 by decide, ← Int.ediv_ediv_of_nonneg (by positivity)] at h2
  obtain ⟨a, ha, hlo, hhi⟩ := residue_triple z _ (by positivity) h0 h1 h2
  have hh : Int.fract ((z:ℝ) / 10^(k+3)) =
      ((z % ((10:ℤ)^k * 1000) : ℤ) : ℝ) / ((10:ℝ)^k * 1000) := by
    simpa [pow_add, show (10:ℕ)^3 = 1000 by decide, show (10:ℤ)^3 = 1000 by decide,
      show (10:ℝ)^3 = 1000 by norm_num] using
      (Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := z) (n := 10^(k+3)))
  unfold InArcs
  rw [hh]
  refine ⟨a,ha,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have hl := (Int.cast_le (R := ℝ)).mpr hlo
    push_cast at hl
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have hu := (Int.cast_le (R := ℝ)).mpr hhi
    push_cast at hu
    linarith


noncomputable def testProduct (p : ℝ → ℝ) (h : ℕ) (x : ℝ) :=
  ∏ i ∈ range h, p (100^i * x)

theorem product_nonneg {p : ℝ → ℝ} (hp : ∀ x, 0 ≤ p x) (h : ℕ) (x : ℝ) :
    0 ≤ testProduct p h x := prod_nonneg (fun _ _ => hp _)

/-- The triples start two positions apart. Each argument of the product
therefore sees three allowed digits from the very same tested block. -/
theorem product_on_blocks {p : ℝ → ℝ} (hg : ∀ x, InArcs x → 2.007 ≤ p x)
    (height : ℕ → ℕ) (l : ℕ) (hlen : 2*height (l+1)+1 ≤ topIndex (l+1))
    (z : ℤ) (hz : passes (blocks height l) z) :
    (2.007:ℝ)^(height (l+1)) ≤
      testProduct p (height (l+1)) ((z:ℝ) / 10^topIndex (l+1)) := by
  let b := topIndex (l+1)
  have he : (2.007:ℝ)^(height (l+1)) = ∏ _i ∈ range (height (l+1)), (2.007:ℝ) := by simp
  rw [he]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) ?_
  intro i hi
  have hi' := mem_range.mp hi
  let k := b - 2*i - 3
  have hb : b = 2*i + (k+3) := by unfold k b; omega
  have hd (j : ℕ) (hj : j ≤ 2) : z / 10^(k+j) % 10 < 5 := by
    apply hz
    refine mem_union_right _ (mem_Ico.mpr ?_)
    unfold k b
    omega
  have hx : (100:ℝ)^i * ((z:ℝ) / 10^b) = (z:ℝ) / 10^(k+3) := by
    rw [hb, pow_add, pow_mul, show (10:ℝ)^2 = 100 by norm_num]
    field_simp
  apply hg
  rw [show topIndex (l+1) = b from rfl, hx]
  exact triple_arc z k (hd 0 (by decide)) (hd 1 (by decide)) (hd 2 (by decide))

noncomputable def classTest (p : ℝ → ℝ) (height : ℕ → ℕ) (l : ℕ) (τ : ℤ) (m : ℕ) :=
  testProduct p (height (l+1)) (((2:ℝ)^m - τ) / 10^topIndex (l+1))

/-- The upper bound on the test sum is where exponential cancellation is needed. -/
def TestSumBound (p : ℝ → ℝ) (height : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ τ : ℤ, ∀ a < classModulus l,
    (∑ m ∈ lowerClass l τ a, classTest p height l τ m) ≤ C * (lowerClass l τ a).card

theorem saving_of_test {p : ℝ → ℝ} {height : ℕ → ℕ}
    (hlen : ∀ l, 2*height (l+1)+1 ≤ topIndex (l+1))
    (hp : ∀ x, 0 ≤ p x) (hg : ∀ x, InArcs x → 2.007 ≤ p x)
    (hs : TestSumBound p height) : ClassSaving height := by
  classical
  obtain ⟨C,hC,h⟩ := hs
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  intro τ a ha
  refine le_trans (positive_test_bound (both_subset height l τ a)
    (fun m _ => product_nonneg hp _ _) ?_) (hl τ a ha)
  intro m hm
  have hd := (mem_filter.mp (mem_filter.mp hm).1).2
  simpa [classTest] using product_on_blocks hg height l (hlen l) ((2:ℤ)^m - τ) hd

end EvenPowerDigits
