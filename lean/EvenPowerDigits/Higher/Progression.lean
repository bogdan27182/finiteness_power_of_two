import EvenPowerDigits.WordParameters

/-! The general progression of Section 4, with no restriction that
w be the largest admissible width. We keep the quotient variable y. -/

namespace EvenPowerDigits.Higher

open Finset Lift
open scoped Classical

variable {s w m T : ℕ} {τ : ℤ}

def Low (s m : ℕ) (τ : ℤ) := passes (range s) ((2:ℤ)^m - τ)

def progression (s m T : ℕ) := (range T).image (fun t => m + period s * t)

noncomputable def segment (s w m T : ℕ) (τ : ℤ) :=
  (progression s m T).filter fun n => Low (s+w) n τ

theorem mem_segment {n : ℕ} :
    n ∈ segment s w m T τ ↔ (∃ t < T, m + period s*t = n) ∧ Low (s+w) n τ := by
  simp [segment,progression]

theorem period_pos (s : ℕ) : 0 < period s := by unfold period; positivity

theorem fixed_low (hw : w ≤ s) (hm : s+w ≤ m) {H : ℤ}
    (hp : (2:ℤ)^period s = 1+5^s*H) (t : ℕ) :
    Low s (m + period s*t) τ ↔ Low s m τ := by
  have hc : (2:ℤ)^(m + period s*t) ≡ 2^m [ZMOD 10^s] :=
    ((shift_congr hw hm hp t).of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))).trans
      (Int.add_mul_emod_self_left _ _ _)
  unfold Low passes
  exact forall_congr' fun i => forall_congr' fun hi =>
    by rw [digit_congr (mem_range.mp hi) (hc.sub_right τ)]

theorem low_of_nonempty (hw : 1 ≤ w) (hws : w ≤ s) (hm : s+w ≤ m)
    (hne : (segment s w m T τ).Nonempty) : Low s m τ := by
  obtain ⟨H,_,hp⟩ := period_unit (show 0 < s by omega)
  obtain ⟨n,hn⟩ := hne
  obtain ⟨⟨t,_,rfl⟩,ht⟩ := mem_segment.mp hn
  exact (fixed_low hws hm hp t).mp (passes_split.mp ht).1

def affine (w : ℕ) (c d : ℤ) (t : ℕ) := ((c*t+d)%5^w).toNat

theorem affine_lt (w : ℕ) (c d : ℤ) (t : ℕ) : affine w c d t < 5^w := by
  unfold affine
  exact (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (by
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity))

theorem affine_congr (w : ℕ) (c d : ℤ) (t : ℕ) :
    (affine w c d t:ℤ) ≡ c*t+d [ZMOD 5^w] := by
  rw [affine,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.mod_modEq _ _

theorem affine_param {c d L : ℤ} {y t : ℕ} (ht : t < 5^w) (hy : y < 5^w)
    (hl : L*c ≡ 1 [ZMOD 5^w]) :
    affine w c d t = y ↔ param w L d y = t := by
  have h₀ := affine_congr w c d t
  have h₁ := param_congr w L d y
  constructor
  · intro h
    rw [h] at h₀
    apply Nat.ModEq.eq_of_lt_of_lt _ (param_lt _ _ _ _) ht
    apply Int.natCast_modEq_iff.mp
    push_cast
    have hh := (h₀.sub_right d).mul_left L
    rw [add_sub_cancel_right,← mul_assoc] at hh
    simpa using h₁.trans (hh.trans (hl.mul_right t))
  intro h
  rw [h] at h₁
  apply Nat.ModEq.eq_of_lt_of_lt _ (affine_lt _ _ _ _) hy
  apply Int.natCast_modEq_iff.mp
  push_cast
  have hh := h₁.mul_left c
  rw [← mul_assoc,mul_comm c L] at hh
  simpa using h₀.trans ((hh.trans (hl.mul_right ((y:ℤ)-d))).add_right d)

theorem passes_word {z : ℤ} {X : ℕ} (hx : X < 10^w)
    (hc : (X:ℤ) ≡ z [ZMOD 10^w]) : passes (range w) z ↔ X ∈ words w := by
  rw [words,mem_filter,mem_range,and_iff_right hx,← passes_nat]
  exact forall_congr' fun i => forall_congr' fun hi =>
    by rw [digit_congr (mem_range.mp hi) hc]

structure Affine (s w m : ℕ) (τ : ℤ) where
  v : ℕ
  c : ℤ
  d : ℤ
  hv : v < 2^w
  hc : ¬ 5 ∣ c
  pass : ∀ t : ℕ, Low (s+w) (m + period s*t) τ ↔ affine w c d t ∈ Y w v

/-- Lemma 4.1. The test equivalence holds for all nonnegative progression
parameters, including every complete or partial period. -/
theorem affine_exists (hw : 1 ≤ w) (hws : w ≤ s) (hm : s+w ≤ m)
    (hlo : Low s m τ) : Nonempty (Affine s w m τ) := by
  obtain ⟨H,hH,hp⟩ := period_unit (show 0 < s by omega)
  let V := ((2:ℤ)^m-τ)/10^s
  let v := (V%2^w).toNat
  let d := V/2^w
  let c := (2:ℤ)^(m-(s+w))*H
  have hv : v < 2^w := (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (by
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity))
  have hv' : (v:ℤ)+2^w*d = V := by
    unfold v d
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),Int.emod_add_mul_ediv]
  have hc : (2:ℤ)^w*c = 2^(m-s)*H := by
    unfold c
    rw [← mul_assoc,← pow_add,show w+(m-(s+w))=m-s by omega]
  refine ⟨v,c,d,hv,unit_mul (unit_two _) hH,fun t => ?_⟩
  let y := affine w c d t
  have hy : y < 5^w := affine_lt _ _ _ _
  have hx : v+2^w*y < 10^w := by
    rw [show (10:ℕ) = 2*5 by decide, mul_pow]
    have := Nat.mul_le_mul_left (2^w) (show y+1 ≤ 5^w from hy)
    rw [Nat.mul_succ] at this
    omega
  have he : ((v+2^w*y:ℕ):ℤ) ≡ V + 2^(m-s)*H*t [ZMOD 10^w] := by
    have hy' := (affine_congr w c d t).mul_left' (c := (2:ℤ)^w)
    rw [← mul_pow,show (2:ℤ)*5=10 by decide] at hy'
    push_cast
    refine (hy'.add_left v).trans ?_
    rw [← hc,← hv']
    unfold Int.ModEq
    congr 1
    ring
  change passes (range (s+w)) _ ↔ y ∈ Y w v
  rw [passes_split,Y,mem_filter,mem_range,and_iff_right hy,← passes_word hx
    (he.trans (upper_congr hws hm hp t τ).symm)]
  exact and_iff_right ((fixed_low hws hm hp t).mpr hlo)

theorem Affine.reindex (A : Affine s w m τ) {L : ℤ} (hl : L*A.c ≡ 1 [ZMOD 5^w])
    (hT : T ≤ 5^w) (g : ℕ → ℂ) :
    ∑ n ∈ segment s w m T τ, g n =
      ∑ y ∈ Y w A.v, if param w L A.d y < T then
        g (m + period s * param w L A.d y) else 0 := by
  rw [← sum_filter]
  symm
  have he (y) (hy : y ∈ Y w A.v) :
      affine w A.c A.d (param w L A.d y) = y :=
    (affine_param (param_lt _ _ _ _) (mem_range.mp (mem_filter.mp hy).1) hl).mpr rfl
  refine sum_bij (fun y _ => m + period s * param w L A.d y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    refine mem_segment.mpr ⟨⟨_,h,rfl⟩,(A.pass _).mpr ?_⟩
    rwa [he y hy]
  · intro x hx y hy h
    have hh := Nat.eq_of_mul_eq_mul_left (period_pos _) (Nat.add_left_cancel h)
    exact (he x (mem_filter.mp hx).1).symm.trans
      ((congrArg (affine w A.c A.d) hh).trans (he y (mem_filter.mp hy).1))
  · intro n hn
    obtain ⟨⟨t,ht,rfl⟩,hp⟩ := mem_segment.mp hn
    have ht' := ht.trans_le hT
    have hy := (A.pass _).mp hp
    have hh := (affine_param ht' (affine_lt _ _ _ _) hl).mp (rfl :
      affine w A.c A.d t = _)
    exact ⟨_,mem_filter.mpr ⟨hy,hh.symm ▸ ht⟩,by rw [hh]⟩

theorem Affine.card (A : Affine s w m τ) (hw : 1 ≤ w) :
    ((segment s w m (5^w) τ).card:ℤ) = f w A.v := by
  obtain ⟨L,_,hl⟩ := inverse A.hc w hw
  have h := A.reindex hl le_rfl (fun _ => 1)
  simp [param_lt] at h
  rw [← Y_card A.hv]
  exact_mod_cast h

end EvenPowerDigits.Higher
