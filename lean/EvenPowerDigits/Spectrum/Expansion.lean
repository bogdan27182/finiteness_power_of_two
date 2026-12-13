import EvenPowerDigits.Spectrum.Terms

namespace EvenPowerDigits.Spectrum

open Finset

abbrev Code (h : ℕ) := Fin h → Letter

variable {h : ℕ}

def key (s : Code h) : ℤ := ∑ i : Fin h, 100^i.val * freq (s i)

noncomputable def weight (s : Code h) : ℂ := ∏ i : Fin h, amp (s i)

noncomputable def product (h : ℕ) (x : ℝ) : ℂ := testProduct digitPolynomial h x

theorem key_head (s : Code (h+1)) :
    key s = freq (s 0) + 100 * key (Fin.tail s) := by
  rw [key,Fin.sum_univ_succ,key,mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,Fin.tail]

theorem weight_head (s : Code (h+1)) : weight s = amp (s 0) * weight (Fin.tail s) :=
  Fin.prod_univ_succ _

theorem key_injective (h : ℕ) : Function.Injective (key (h := h)) := by
  induction h with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ h ih =>
    intro s t he
    rw [key_head,key_head] at he
    obtain ⟨hl,hr⟩ := frequency_unique (freq_abs _) (freq_abs _) he
    have hh := freq_injective hl
    have ht := ih hr
    rw [← Fin.cons_self_tail s,← Fin.cons_self_tail t,hh,ht]

theorem zero_key (h : ℕ) : key (h := h) (fun _ => none) = 0 := by simp [key,freq]

theorem zero_weight (h : ℕ) : weight (h := h) (fun _ => none) = 1 := by simp [weight,amp]

theorem total_mass (h : ℕ) : ∑ s : Code h, ‖weight s‖ = 3.295^h := by
  simp only [weight,norm_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin h => Letter) (fun _ d => ‖amp d‖)]
  simp_rw [mass_letters]
  simp

theorem e_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,e_add,ih]

theorem expansion (h : ℕ) (x : ℝ) :
    product h x = ∑ s : Code h, weight s * e ((key s:ℝ)*x) := by
  rw [product,testProduct,← Fin.prod_univ_eq_prod_range,Complex.ofReal_prod]
  simp_rw [digit_expansion]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,weight,key,Int.cast_sum,sum_mul,e_sum]
  congr 1
  apply prod_congr rfl
  intro i _
  push_cast
  ring_nf

end EvenPowerDigits.Spectrum
