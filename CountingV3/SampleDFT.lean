module

public import CountingV3.LawTables

@[expose] public section


namespace CountingV3.Projected.Sample
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {N : ℕ} [NeZero N]
theorem npos : (0:ℝ) < N := by exact_mod_cast NeZero.pos N

def ch (a : ZMod N) := e (a.val/(N:ℝ))
def dft (f : ZMod N → ℂ) (ξ : ZMod N) :=
  (∑ a, f a * ch (a*ξ)) / (N:ℂ)

theorem ch_int (u : ℤ) : ch (u:ZMod N) = e (u/(N:ℝ)) := by
  let a := (u : ZMod N)
  have he : (u:ZMod N) = (a.val:ℤ) := by simp [a]
  obtain ⟨k,hk⟩ := ((ZMod.intCast_eq_intCast_iff ..).mp he).dvd
  have hh : (a.val:ℝ)-u = N*k := by exact_mod_cast hk
  have := npos (N := N)
  rw [ch,show (a.val:ℝ)/N = u/N+k by field_simp; linarith,e_add,e_int,mul_one]

theorem ch_nat (u : ℕ) : ch (u:ZMod N) = e (u/(N:ℝ)) := by
  rw [← Int.cast_natCast,ch_int,Int.cast_natCast]

theorem ch_add (a b : ZMod N) : ch (a+b) = ch a * ch b := by
  rw [show a+b = ↑(a.val+b.val) by simp,ch_nat,Nat.cast_add,add_div,e_add]
  rfl

theorem ch_conj (a : ZMod N) : conj (ch a) = ch (-a) := by
  rw [show -a = ↑(-(a.val:ℤ)) by simp,ch_int,ch,e,e,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Int.cast_neg,Int.cast_natCast,neg_div,
    mul_neg,Complex.ofReal_neg,neg_mul]

theorem ch_sum (a : ZMod N) :
    ∑ ξ, ch (a * ξ) = if a = 0 then (N:ℂ) else 0 := by
  have he : (N:ℤ) ∣ (a.val:ℤ) ↔ a = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val]
  have h := orthogonal (N := N) (NeZero.pos _) (a.val:ℤ)
  simp only [he,dirichlet,Int.cast_natCast] at h
  rw [← h]
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ ?_
  · intro j hj
    exact ⟨j,mem_univ _,(ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩
  · intro i _
    rw [show a*i = ↑(a.val*i.val) by simp,ch_nat,Nat.cast_mul]
    congr 1
    ring

theorem parseval {α : Type} (s : Finset α) (g : α → ZMod N)
    (h : Set.InjOn g ↑s) (f : α → ℂ) :
    ∑ ξ, ‖∑ a ∈ s, f a * ch (g a*ξ)‖^2 = (∑ a ∈ s, ‖f a‖^2) * N := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  have hx (b : α) : ∑ ξ, (f b * ch (g b * ξ)) * conj (f a * ch (g a * ξ)) =
      f b * conj (f a) * (if g b-g a = 0 then (N:ℂ) else 0) := by
    rw [← ch_sum,mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [map_mul,ch_conj,mul_mul_mul_comm,← ch_add,← sub_eq_add_neg,← sub_mul]
  simp_rw [hx]
  rw [sum_eq_single_of_mem a ha]
  · simp
  intro b hb he
  rw [if_neg (sub_ne_zero.mpr fun e => he (h hb ha e)),mul_zero]

theorem energy (f : ZMod N → ℂ) :
    ∑ ξ, ‖dft f ξ‖^2 = (∑ a, ‖f a‖^2) / N := by
  have := npos (N := N)
  simp only [dft,norm_div,Complex.norm_natCast,div_pow,← sum_div,
    parseval univ (fun a : ZMod N => a) (fun _ _ _ _ h => h) f]
  field_simp

theorem inverse (f : ZMod N → ℂ) (a : ZMod N) :
    ∑ ξ, dft f ξ * ch (-(a*ξ)) = f a := by
  simp only [dft,div_mul_eq_mul_div,← sum_div,sum_mul,mul_assoc,← ch_add,
    ← sub_eq_add_neg,← sub_mul]
  rw [sum_comm]
  simp [← mul_sum,ch_sum,sub_eq_zero,NeZero.ne N]

theorem shift (f : ZMod N → ℂ) (b ξ : ZMod N) :
    dft (fun a => f (b+a)) ξ = dft f ξ * ch (-(b*ξ)) := by
  rw [dft,dft,div_mul_eq_mul_div,sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft b) (fun a => f a*ch (a*ξ)*ch (-(b*ξ)))]
  refine sum_congr rfl fun a _ => ?_
  change _ = f (b+a)*ch ((b+a)*ξ)*_
  rw [mul_assoc,← ch_add,add_mul,add_right_comm,add_neg_cancel,zero_add]

theorem sub (f g : ZMod N → ℂ) (ξ : ZMod N) :
    dft (fun a => f a - g a) ξ = dft f ξ - dft g ξ := by
  simp only [dft,sub_mul,sum_sub_distrib,sub_div]

end
end CountingV3.Projected.Sample
