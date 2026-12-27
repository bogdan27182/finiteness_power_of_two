module

public import EvenPowerDigits.Dimension.Paper.Parameters

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

variable (S : System) (n M : ℕ)

def inBall (i : Level S.p (S.e*n)) :=
  (S.words n).filter fun w : ℕ => (w : Level S.p (S.e*n)) = i

def shift (w : ℕ) : Level S.p M := ↑(w / S.p^(S.e*n))

def shifts (i : Level S.p (S.e*n)) := (inBall S n i).image (shift S n M)

theorem inBall_mass (i : Level S.p (S.e*n)) :
    S.mass (S.e*n) i = (inBall S n i).card / (S.D.card:ℝ)^n := by
  rw [← S.prefix_eq (le_refl (S.e*n)),inBall,indicator_sum]
  rfl

theorem shift_prefix (w : ℕ) :
    join (w:Level S.p (S.e*n)) (shift S n M w) =
      (w:Level S.p (S.e*n+M)) := by
  rw [shift,join_nat,Nat.mod_add_div]

theorem shift_join (w z : ℕ) :
    join (w:Level S.p (S.e*n)) (shift S n M w + (scaling S n M : Level S.p M) * (z:Level S.p M)) =
      ↑(w + S.base^n*z) := by
  rw [shift,scaling_val,← Nat.cast_mul,← Nat.cast_add,join_nat,System.base,System.P,
    mul_pow,← pow_mul]
  congr 1
  rw [mul_add,← add_assoc,Nat.mod_add_div,mul_assoc]

theorem join_iff (i : Level S.p (S.e*n)) (x : Level S.p M) (w z : ℕ) :
    ((w + S.base^n*z:ℕ) : Level S.p (S.e*n+M)) = join i x ↔
      (w:Level S.p (S.e*n)) = i ∧ (z:Level S.p M) = undo S n M (x-shift S n M w) := by
  rw [← shift_join S n M,join_inj,undo_apply]
  apply and_congr_right
  intro _
  conv_rhs => rw [← Units.mul_right_inj (scaling S n M),
    Units.mul_inv_cancel_left,eq_sub_iff_add_eq,add_comm]

theorem shift_inj (hM : S.e*n + M = S.separatedDepth*n) (i : Level S.p (S.e*n)) :
    Set.InjOn (shift S n M) ↑(inBall S n i) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine S.separated n hx hy ?_
  change (x : Level S.p (S.separatedDepth*n)) = y
  rw [← hM,← shift_prefix S n M x,← shift_prefix S n M y,he,hx',hy']

theorem shifts_size (hM : S.e*n + M = S.separatedDepth*n) (i : Level S.p (S.e*n)) :
    ((shifts S n M i).card:ℝ) = (S.D.card:ℝ)^n * S.mass (S.e*n) i := by
  rw [shifts,card_image_of_injOn (shift_inj S n M hM i),inBall_mass,
    mul_div_cancel₀ _ (pow_pos S.D_pos _).ne']

theorem combined_mass (i : Level S.p (S.e*n)) (x : Level S.p M) :
    S.mass (S.e*n+M) (join i x) =
      (∑ w ∈ inBall S n i, tail S n M (x-shift S n M w)) / (S.D.card:ℝ)^n := by
  rw [S.split_mass n M _ (by rw [Nat.mul_add];exact Nat.add_le_add_left (S.depth_le _) _),
    inBall,sum_filter]
  congr 1
  apply sum_congr rfl
  intro w _
  simp_rw [join_iff]
  by_cases hw : (w:Level S.p (S.e*n)) = i <;>
    simp [hw,tail,System.mass,System.prefixMass,System.hits]

theorem combined_conv (hM : S.e*n + M = S.separatedDepth*n) (i : Level S.p (S.e*n))
    (x : Level S.p M) :
    S.mass (S.e*n+M) (join i x) =
      convolution (shifts S n M i) (tail S n M) x / (S.D.card:ℝ)^n := by
  rw [combined_mass,convolution,shifts,sum_image (shift_inj S n M hM i)]

theorem join_sum (f : Level S.p (S.e*n+M) → ℝ) :
    ∑ i : Level S.p (S.e*n), ∑ x : Level S.p M, f (join i x) = ∑ z, f z := by
  have hh : Function.Bijective (fun z : Level S.p (S.e*n) × Level S.p M =>
      join z.1 z.2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h => Prod.ext ((join_inj.mp h).1) ((join_inj.mp h).2),?_⟩
    rw [Fintype.card_prod,ZMod.card,ZMod.card,ZMod.card,pow_add]
  have he := (Equiv.ofBijective _ hh).sum_comp f
  rw [Fintype.sum_prod_type] at he
  exact he

end
end EvenPowerDigits.Dim.Paper
