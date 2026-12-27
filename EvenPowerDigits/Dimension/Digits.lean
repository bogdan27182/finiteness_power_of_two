module

public import EvenPowerDigits.Dimension.Projection

@[expose] public section


/-! A digit system in base P*c with P=p^e. Words of a fixed length are
represented by integers, including all leading zeros allowed by the alphabet. -/

namespace EvenPowerDigits.Dim

open Finset

def language (b : ℕ) (D : Finset ℕ) (n : ℕ) :=
  (range (b^n)).filter fun x => ∀ i ∈ range n, x / b^i % b ∈ D

theorem mem_language {b n x : ℕ} {D : Finset ℕ} :
    x ∈ language b D n ↔ x < b^n ∧ ∀ i < n, x / b^i % b ∈ D := by
  simp [language]

theorem language_split {b : ℕ} (hb : 0 < b) (D : Finset ℕ) (n m x : ℕ) :
    x ∈ language b D (n+m) ↔ x % b^n ∈ language b D n ∧ x / b^n ∈ language b D m := by
  have low (i : ℕ) (hi : i < n) :
      x%b^n / b^i % b = x / b^i % b := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x,
      ← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hi)]
  have high (i : ℕ) : x / b^n / b^i % b = x / b^(n+i) % b := by
    rw [Nat.div_div_eq_div_mul, pow_add]
  rw [mem_language,mem_language,mem_language, Nat.div_lt_iff_lt_mul (by positivity),
    pow_add, mul_comm (b^m)]
  constructor
  · rintro ⟨hl,hh⟩
    refine ⟨⟨Nat.mod_lt _ (by positivity),fun i hi => ?_⟩,hl,fun i hi => ?_⟩
    · rw [low i hi]; exact hh i (by omega)
    · rw [high]; exact hh _ (by omega)
  · rintro ⟨⟨_,h₁⟩,hl,h₂⟩
    refine ⟨hl,fun i hi => ?_⟩
    by_cases h : i < n
    · rw [← low i h]; exact h₁ i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [← high]
    exact h₂ j (by omega)

theorem language_sum {b : ℕ} (hb : 0 < b) (D : Finset ℕ) (n m : ℕ)
    {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ x ∈ language b D (n+m), f x =
      ∑ y ∈ language b D n, ∑ z ∈ language b D m, f (y + b^n*z) := by
  rw [← sum_product']
  symm
  have he (y z : ℕ) (hy : y ∈ language b D n) :
      (y+b^n*z)/b^n = z ∧ (y+b^n*z)%b^n = y :=
    (Nat.div_mod_unique (by positivity)).mpr ⟨rfl,(mem_language.mp hy).1⟩
  refine sum_bij' (fun p _ => p.1 + b^n*p.2) (fun x _ => (x%b^n,x/b^n))
    ?_ ?_ ?_ (fun x _ => Nat.mod_add_div x _) (fun _ _ => rfl)
  · rintro ⟨y,z⟩ hp
    obtain ⟨hy,hz⟩ := mem_product.mp hp
    rw [language_split hb]
    exact ⟨(he y z hy).2.symm ▸ hy,(he y z hy).1.symm ▸ hz⟩
  · intro x hx
    exact mem_product.mpr ((language_split hb _ _ _ _).mp hx)
  · rintro ⟨y,z⟩ hp
    have h := he y z (mem_product.mp hp).1
    exact Prod.ext h.2 h.1

theorem language_one {b : ℕ} {D : Finset ℕ} (h : D ⊆ range b) : language b D 1 = D := by
  ext x
  simp [language]
  exact ⟨fun ⟨hl,hx⟩ => by rwa [Nat.mod_eq_of_lt hl] at hx,fun hx =>
    ⟨mem_range.mp (h hx),by rwa [Nat.mod_eq_of_lt (mem_range.mp (h hx))]⟩⟩

theorem language_card {b : ℕ} (hb : 0 < b) {D : Finset ℕ} (h : D ⊆ range b) (n : ℕ) :
    (language b D n).card = D.card^n := by
  induction n with
  | zero => simp [language]
  | succ n ih =>
    have he := language_sum hb D n 1 (fun _ => (1:ℕ))
    simp [language_one h,ih,pow_succ] at he ⊢
    exact he

/-- The integer value of an ordered n-tuple, least significant digit first. -/
def value (b : ℕ) {D : Finset ℕ} {n : ℕ} (w : Fin n → D) :=
  ∑ i : Fin n, (w i).val * b^i.val

theorem value_digits {b : ℕ} (hb : 0 < b) {D : Finset ℕ} (h : D ⊆ range b)
    {n : ℕ} (w : Fin n → D) :
    value b w < b^n ∧ ∀ i : Fin n, value b w / b^i.val % b = (w i).val := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    let v := fun i : Fin n => w i.succ
    have he : value b w = (w 0).val + b * value b v := by
      unfold value v
      rw [Fin.sum_univ_succ, mul_sum]
      simp only [Fin.val_zero, pow_zero,mul_one,Fin.val_succ,pow_succ']
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    obtain ⟨hl,hh⟩ := ih v
    have hw : (w 0).val < b := mem_range.mp (h (w 0).property)
    have hv : value b w / b = value b v ∧ value b w % b = (w 0).val :=
      (Nat.div_mod_unique hb).mpr ⟨he.symm,hw⟩
    constructor
    · rw [pow_succ,← Nat.div_lt_iff_lt_mul hb,hv.1]
      exact hl
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hv.2
      | succ i =>
        rw [Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,hv.1]
        exact hh i

theorem value_words {b : ℕ} (hb : 0 < b) {D : Finset ℕ} (h : D ⊆ range b) (n : ℕ) :
    (univ.image (value b (n := n) (D := D))) = language b D n := by
  have hm : univ.image (value b (n := n) (D := D)) ⊆ language b D n := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hh⟩ := value_digits hb h w
    refine mem_language.mpr ⟨hl,fun i hi => ?_⟩
    rw [show value b w / b^i % b = (w ⟨i,hi⟩).val from hh ⟨i,hi⟩]
    exact (w _).property
  apply eq_of_subset_of_card_le hm
  have hi : Function.Injective (value b (n := n) (D := D)) := by
    intro v w he
    funext i
    exact Subtype.ext (by rw [← (value_digits hb h v).2 i, he, (value_digits hb h w).2 i])
  rw [card_image_of_injective _ hi, language_card hb h]
  simp

structure System where
  p : ℕ
  prime : p.Prime
  e : ℕ
  exponent : 0 < e
  c : ℕ
  extra : 2 ≤ c
  unit : p.Coprime c
  D : Finset ℕ
  digits : D ⊆ range (p^e*c)
  many : 2 ≤ D.card

namespace System

variable (S : System)

def P := S.p^S.e

def base := S.P*S.c

theorem P_large : 1 < S.P := one_lt_pow₀ S.prime.one_lt S.exponent.ne'

instance : NeZero S.P := ⟨(zero_lt_one.trans S.P_large).ne'⟩

theorem base_pos : 0 < S.base := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne _))
  (lt_of_lt_of_le (by decide : 0 < 2) S.extra)

abbrev words (n : ℕ) := language S.base S.D n

theorem words_card (n : ℕ) : (S.words n).card = S.D.card^n :=
  language_card S.base_pos S.digits n

def fiber (n : ℕ) (x : Level S.P n) := (S.words n).filter fun w : ℕ => (w : Level S.P n) = x

noncomputable def F (n : ℕ) (x : Level S.P n) : ℝ := (S.fiber n x).card

theorem F_nonneg (n : ℕ) (x : Level S.P n) : 0 ≤ S.F n x := by unfold F; positivity

theorem F_total (n : ℕ) : (∑ x, S.F n x) = (S.D.card:ℝ)^n := by
  have h := sum_fiberwise (S.words n) (fun w => (w : Level S.P n)) (fun _ => (1:ℝ))
  simpa [F,fiber,words_card] using h

end System
end EvenPowerDigits.Dim
