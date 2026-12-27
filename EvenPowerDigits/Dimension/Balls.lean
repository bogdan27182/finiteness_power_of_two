module

public import EvenPowerDigits.Dimension.Maxima

@[expose] public section


/-! The finite-dimensional distributions. A prefix of n digits already
determines all balls down to depth en. -/

namespace EvenPowerDigits.Dim.System

noncomputable section

open Finset Real

variable (S : System) {t u n m : ℕ}

instance : NeZero S.p := ⟨S.prime.ne_zero⟩

theorem depth_le (t : ℕ) : t ≤ S.e*t := Nat.le_mul_of_pos_left _ S.exponent

theorem tail_dvd (ht : t ≤ S.e*n) : S.p^t ∣ S.base^n := by
  rw [base,P,mul_pow,← pow_mul]
  exact (pow_dvd_pow _ ht).trans (dvd_mul_right _ _)

def hits (n t : ℕ) (x : Level S.p t) : ℝ :=
  ∑ w ∈ S.words n, if (w : Level S.p t) = x then 1 else 0

def prefixMass (n t : ℕ) (x : Level S.p t) := S.hits n t x / (S.D.card:ℝ)^n

def mass (t : ℕ) (x : Level S.p t) := S.prefixMass t t x

def maxMass (t : ℕ) := univ.sup' univ_nonempty (S.mass t)

def moment (q : ℝ) (t : ℕ) := ∑ x, S.mass t x ^ q

theorem prefix_add (ht : t ≤ S.e*n) (m : ℕ) (x : Level S.p t) :
    S.prefixMass (n+m) t x = S.prefixMass n t x := by
  have he : (↑(S.base^n) : Level S.p t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (S.tail_dvd ht)
  have hc : S.hits (n+m) t x = S.hits n t x * S.D.card^m := by
    unfold hits words
    rw [language_sum S.base_pos,sum_mul]
    apply sum_congr rfl
    intro w _
    have hh := S.words_card m
    unfold words at hh
    simp only [Nat.cast_add,Nat.cast_mul,he,zero_mul,add_zero,sum_const,nsmul_eq_mul,
      hh,Nat.cast_pow]
    rw [mul_comm]
  unfold prefixMass
  rw [hc,pow_add,mul_div_mul_right _ _ (pow_pos S.D_pos _).ne']

theorem prefix_eq (ht : t ≤ S.e*n) (x : Level S.p t) :
    S.prefixMass n t x = S.mass t x := by
  rw [← S.prefix_add ht t,add_comm n,S.prefix_add (S.depth_le t)]
  rfl

theorem mass_nonneg (t : ℕ) (x : Level S.p t) : 0 ≤ S.mass t x := by
  unfold mass prefixMass hits
  positivity

theorem mass_zero (x : Level S.p 0) : S.mass 0 x = 1 := by
  have hx : x = 0 := by
    rw [← proj_self x,proj_zero]
  simp [mass,prefixMass,hits,words,language,hx,filter_singleton]

theorem total (t : ℕ) : ∑ x, S.mass t x = 1 := by
  unfold mass prefixMass hits
  rw [← sum_div,sum_comm]
  simp [words_card,(pow_pos S.D_pos t).ne']

theorem refine_mass (h : t ≤ u) (x : Level S.p t) :
    ∑ y : Level S.p u with proj t y = x, S.mass u y = S.mass t x := by
  rw [← S.prefix_eq (h.trans (S.depth_le u))]
  unfold mass prefixMass hits
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  simp [proj_nat h]

theorem refine_le (h : t ≤ u) (y : Level S.p u) :
    S.mass u y ≤ S.mass t (proj t y) := by
  rw [← S.refine_mass h]
  exact single_le_sum (f := S.mass u) (fun z _ => S.mass_nonneg _ _)
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem mass_le (t : ℕ) (x : Level S.p t) : S.mass t x ≤ S.maxMass t :=
  le_sup' _ (mem_univ _)

theorem max_attained (t : ℕ) : ∃ x, S.maxMass t = S.mass t x := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup' univ_nonempty (S.mass t)
  exact ⟨x,h⟩

theorem max_zero : S.maxMass 0 = 1 := by
  obtain ⟨x,h⟩ := S.max_attained 0
  rw [h,S.mass_zero]

theorem max_anti : Antitone S.maxMass := by
  intro t u hu
  obtain ⟨x,h⟩ := S.max_attained u
  rw [h]
  exact (S.refine_le hu x).trans (S.mass_le _ _)

theorem max_pos (t : ℕ) : 0 < S.maxMass t := by
  by_contra! h
  have h₀ : ∑ x, S.mass t x ≤ 0 := sum_nonpos fun x _ => (S.mass_le _ x).trans h
  rw [total] at h₀
  exact one_pos.not_ge h₀

theorem moment_lower {q : ℝ} (t : ℕ) : S.maxMass t ^ q ≤ S.moment q t := by
  obtain ⟨x,h⟩ := S.max_attained t
  rw [h]
  exact single_le_sum (f := fun z => S.mass t z ^ q)
    (fun z _ => rpow_nonneg (S.mass_nonneg _ _) _) (mem_univ x)

theorem moment_pos (q : ℝ) (t : ℕ) : 0 < S.moment q t :=
  lt_of_lt_of_le (rpow_pos_of_pos (S.max_pos _) _) (S.moment_lower _)

theorem moment_anti {q : ℝ} (hq : 1 < q) : Antitone (S.moment q) := by
  intro t u hu
  unfold moment
  rw [← sum_fiberwise _ (proj t)]
  apply sum_le_sum
  intro z _
  have split (t : ℕ) (x : Level S.p t) : S.mass t x ^ q =
      S.mass t x ^ (q-1) * S.mass t x := by
    conv_lhs => rw [show q = q-1+1 by ring,rpow_add' (S.mass_nonneg _ _) (by linarith),rpow_one]
  rw [split]
  conv_rhs => rhs; rw [← S.refine_mass hu]
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [split,← (mem_filter.mp hx).2]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (S.mass_nonneg _ _) (S.refine_le hu _) (by linarith)) (S.mass_nonneg _ _)

theorem moment_upper {q : ℝ} (hq : 1 < q) (t : ℕ) : S.moment q t ≤ S.maxMass t ^ (q-1) := by
  conv_rhs => rw [← mul_one (S.maxMass t ^ (q-1))]; rhs; rw [← S.total t]
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  conv_lhs => rw [show q = q-1+1 by ring,rpow_add' (S.mass_nonneg _ _) (by linarith),rpow_one]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (S.mass_nonneg _ _) (S.mass_le _ _) (by linarith)) (S.mass_nonneg _ _)

def depthEquiv (n : ℕ) : Level S.P n ≃+* Level S.p (S.e*n) := ZMod.ringEquivCongr (pow_mul _ _ _).symm

theorem mass_multiple (n : ℕ) (x : Level S.P n) :
    S.mass (S.e*n) (S.depthEquiv n x) = S.F n x / (S.D.card:ℝ)^n := by
  rw [← S.prefix_eq (le_refl (S.e*n)),prefixMass,hits,F,fiber,indicator_sum]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [← map_natCast (S.depthEquiv n)]
  simp only [(S.depthEquiv n).injective.eq_iff]

theorem max_multiple (n : ℕ) : S.maxMass (S.e*n) = S.M n / (S.D.card:ℝ)^n := by
  apply le_antisymm
  · obtain ⟨y,h⟩ := S.max_attained (S.e*n)
    obtain ⟨x,rfl⟩ := (S.depthEquiv n).surjective y
    rw [h,mass_multiple]
    exact div_le_div_of_nonneg_right (S.F_le n x) (by positivity)
  obtain ⟨x,h⟩ := S.attained n
  rw [h,← mass_multiple]
  exact S.mass_le _ _

theorem moment_multiple (q : ℝ) (n : ℕ) :
    S.moment q (S.e*n) = S.Q q n / ((S.D.card:ℝ)^n)^q := by
  unfold moment Q
  rw [← (S.depthEquiv n).toEquiv.sum_comp, sum_div]
  exact sum_congr rfl fun x _ => by
    change S.mass (S.e*n) (S.depthEquiv n x) ^ q = _
    rw [mass_multiple,div_rpow (S.F_nonneg _ _) (by positivity)]

end
end EvenPowerDigits.Dim.System
