module

public import EvenPowerDigits.Dimension.Counting

@[expose] public section


/-! Projections of cyclic groups, and the number of different residues
in a translate orbit. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

abbrev Level (P m : ℕ) := ZMod (P^m)

variable {P m t u s : ℕ}

/-- Reduction by way of the least nonnegative representative. We only use
the homomorphism properties with a proof that t ≤ m. -/
def proj (t : ℕ) (x : Level P m) : Level P t := x.val

variable [NeZero P]

theorem proj_hom (h : t ≤ m) (x : Level P m) :
    proj t x = ZMod.castHom (pow_dvd_pow P h) (Level P t) x := by
  rw [ZMod.castHom_apply,ZMod.cast_eq_val]
  rfl

theorem proj_nat (h : t ≤ m) (x : ℕ) : proj t (x : Level P m) = x := by
  rw [proj_hom h,map_natCast]

theorem proj_add (h : t ≤ m) (x y : Level P m) :
    proj t (x+y) = proj t x + proj t y := by simp only [proj_hom h, map_add]

theorem proj_sub (h : t ≤ m) (x y : Level P m) :
    proj t (x-y) = proj t x - proj t y := by simp only [proj_hom h, map_sub]

@[simp] theorem proj_self (x : Level P m) : proj m x = x := ZMod.natCast_zmod_val x

omit [NeZero P] in
@[simp] theorem proj_zero (x : Level P m) : proj 0 x = 0 := by
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)

theorem proj_proj (h : t ≤ u) (x : Level P m) : proj t (proj u x) = proj t x := by
  unfold proj
  exact proj_nat h x.val

theorem proj_mono {x y : Level P m} (h : t ≤ u) (he : proj u x = proj u y) :
    proj t x = proj t y := by rw [← proj_proj h x,he,proj_proj h]

omit [NeZero P] in
theorem proj_class {x : Level P m} : proj t x = 0 ↔ P^t ∣ x.val :=
  ZMod.natCast_eq_zero_iff _ _

/-- A difference visible at level t+1 has at least p P^(s-1) distinct
multiples at level t+s. -/
theorem order_lower {p e : ℕ} (hp : p.Prime) (he : P = p^e) (hs : 1 ≤ s)
    (x : Level P m) (hx : proj (t+1) x ≠ 0) :
    p * P^(s-1) ≤ addOrderOf (proj (t+s) x) := by
  have hc : ¬P^(t+1) ∣ x.val := mt proj_class.mpr hx
  have hd := Nat.gcd_dvd_left (P^(t+s)) x.val
  have hg := Nat.gcd_dvd_right (P^(t+s)) x.val
  have hp' : 0 < P := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : 0 < P^(t+s) := by positivity
  unfold proj
  rw [ZMod.addOrderOf_coe _ hn.ne', Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ hn)]
  generalize x.val = v at hd hg hc ⊢
  rw [he,← pow_mul] at hd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  rw [he,← pow_mul,hj] at hg
  rw [he,← pow_mul] at hc
  have hj' : j < e*(t+1) := lt_of_not_ge fun h => hc ((pow_dvd_pow p h).trans hg)
  rw [he,← pow_mul,← pow_mul, hj,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right hp.pos
  have h : e * (s-1) + e = e*s := by rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
  rw [Nat.mul_add] at hj' ⊢
  omega

section Orbit

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {U F : Finset G}

omit [DecidableEq G] in
theorem orbit_bound (hu : U.Nonempty) (x : G) (h : ∀ a ∈ U, a+x ∈ U) :
    addOrderOf x ≤ U.card := by
  obtain ⟨a,ha⟩ := hu
  rw [← card_range (addOrderOf x)]
  apply card_le_card_of_injOn (fun i => a + i • x)
  · intro i hi
    clear hi
    change a + i • x ∈ U
    induction i with
    | zero => simpa
    | succ i ih => rw [succ_nsmul,← add_assoc]; exact h _ ih
  · intro i hi j hj he
    exact nsmul_injOn_Iio_addOrderOf (mem_range.mp hi) (mem_range.mp hj) (add_left_cancel he)

theorem one_more (hu : U.Nonempty) {x y : G} (hx : x ∈ F) (hy : y ∈ F)
    {r : ℕ} (hr : r ≤ addOrderOf (x-y)) :
    min r (U.card+1) ≤ (U+F).card := by
  have hsub (x) (h : x ∈ F) : U + {x} ⊆ U + F :=
    add_subset_add Subset.rfl (singleton_subset_iff.mpr h)
  by_cases hc : U.card < (U+F).card
  · exact (min_le_right _ _).trans hc
  have he : U+{y} = U+F :=
    (subset_iff_eq_of_card_le (by rw [card_add_singleton]; exact not_lt.mp hc)).mp (hsub _ hy)
  have h : ∀ a ∈ U, a+(x-y) ∈ U := by
    intro a ha
    have hh : a+x ∈ U+{y} := he.symm ▸ add_mem_add ha hx
    obtain ⟨b,hb,c,hc,hbc⟩ := mem_add.mp hh
    rw [mem_singleton.mp hc] at hbc
    rw [← add_sub_assoc,← hbc,add_sub_cancel_right]
    exact hb
  rw [← he,card_add_singleton]
  exact (min_le_left _ _).trans (hr.trans (orbit_bound hu _ h))

end Orbit

/-- Lemma 5.7. Repeated addition of sets with two choices modulo p fills
the block, even when the sets of choices vary with the summand. -/
theorem fill_block {p s : ℕ} [NeZero p] (hp : p.Prime) (hs : 1 ≤ s)
    (U : Finset (Level p s)) (hu : U.Nonempty) (F : ℕ → Finset (Level p s))
    (hf : ∀ i < p^s, ∃ x ∈ F i, ∃ y ∈ F i, proj 1 x ≠ proj 1 y) :
    U + ∑ i ∈ range (p^s), F i = univ := by
  have hh (k : ℕ) (hk : k ≤ p^s) :
      min (p^s) (k+1) ≤ (U + ∑ i ∈ range k, F i).card := by
    induction k with
    | zero => simpa [min_eq_right (one_le_pow₀ hp.one_le)] using (card_pos.mpr hu)
    | succ k ih =>
      have hn : 0 < p^s := pow_pos hp.pos _
      have h := ih (by omega)
      have ht : (U + ∑ i ∈ range k, F i).Nonempty := card_pos.mp (by omega)
      obtain ⟨x,hx,y,hy,he⟩ := hf k hk
      have hb : proj (0+1) (x-y) ≠ 0 := by
        rw [proj_sub (by omega)]
        exact sub_ne_zero.mpr he
      have h₁ := order_lower (p := p) (e := 1) hp (by simp) hs _ hb
      rw [zero_add,proj_self,← pow_succ',Nat.sub_add_cancel hs] at h₁
      rw [sum_range_succ,← add_assoc]
      exact le_trans (by omega) (one_more ht hx hy h₁)
  apply (subset_iff_eq_of_card_le _).mp (subset_univ _)
  rw [card_univ,ZMod.card]
  exact le_trans (by omega) (hh _ le_rfl)

end EvenPowerDigits.Dim
