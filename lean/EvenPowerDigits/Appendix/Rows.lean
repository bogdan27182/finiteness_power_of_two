import EvenPowerDigits.Appendix.Vector
import EvenPowerDigits.Sup.Proof

namespace EvenPowerDigits.Appendix
namespace Parameters

open Moment

variable {q : Parameters} {i a : ℕ}

theorem checked (h : q.test = true) :
    1000*q.score q.weights q.last q.winner < q.rate*q.divisor q.last q.winner ∧
    ∀ j < q.size, q.p.scale ≤ q.last.getD j 0 ∧ q.last.getD j 0 ≤ 4294967296*q.p.scale ∧
      q.score q.weights q.last j * q.divisor q.last q.winner ≤
      q.score q.weights q.last q.winner * q.divisor q.last j := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true] at h
  refine ⟨h.1,fun j hj => ?_⟩
  have hh := h.2 j (by simpa)
  simpa only [Array.getElem_ofFn,id_eq,decide_eq_true_eq,last] using hh

theorem scale_pos (p : Mode) : (0:ℝ) < p.scale := by cases p <;> norm_num [Mode.scale]

theorem entry_bounds (h : q.test = true) (hi : i < q.m) (ha : a < q.N) :
    q.p.scale ≤ q.entry q.updates i a ∧ q.entry q.updates i a ≤ 4294967296*q.p.scale := by
  obtain ⟨h₁,h₂,_⟩ := (checked h).2 _ (q.flat_lt hi ha)
  unfold entry value
  exact_mod_cast And.intro h₁ h₂

theorem entry_pos (h : q.test = true) (hi : i < q.m) (ha : a < q.N) :
    0 < q.entry q.updates i a :=
  lt_of_lt_of_le (scale_pos _) (entry_bounds h hi ha).1

theorem upper (h : q.test = true) (hi : q.i < q.m) (ha : q.a < q.N) :
    q.ratio q.i q.a < (q.rate:ℝ)/1000 := by
  have hh := (Nat.cast_lt (α := ℝ)).mpr (checked h).1
  rw [winner,Nat.cast_mul,Nat.cast_mul,q.divisor_eq,last,q.score_eq _ hi ha,Nat.cast_ofNat] at hh
  have hs : (0:ℝ) < S := by norm_num [S]
  have hv := entry_pos h hi ha
  rw [ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hs.le q.p.exponent)
  linarith only [hh]

theorem largest (h : q.test = true) (hi : q.i < q.m) (ha : q.a < q.N)
    (hj : i < q.m) (hr : a < q.N) :
    q.ratio i a ≤ q.ratio q.i q.a := by
  have hh := (Nat.cast_le (α := ℝ)).mpr ((checked h).2 _ (q.flat_lt hj hr)).2.2
  rw [winner,Nat.cast_mul,Nat.cast_mul,q.divisor_eq,q.divisor_eq,last,
    q.score_eq _ hi ha,q.score_eq _ hj hr] at hh
  have hs : (0:ℝ) < S := by norm_num [S]
  have hv := entry_pos h hi ha
  have hw := entry_pos h hj hr
  rw [ratio,ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hs q.p.exponent) 2)
  linarith only [hh]

structure Valid (q : Parameters) : Prop where
  grid : 10*q.m ∣ 4000
  ri : q.i < q.m
  ra : q.a < q.N
  rate : 1000 ≤ q.rate
  check : q.test = true

theorem certificate (h : q.Valid) :
    (∀ i < q.m, ∀ a < q.N, 0 < q.value q.updates i a) ∧
    IsGreatest {r : ℝ | ∃ i < q.m, ∃ a < q.N, r = q.ratio i a} (q.ratio q.i q.a) ∧
    q.ratio q.i q.a < (q.rate:ℝ)/1000 := by
  refine ⟨?_,⟨⟨_,h.ri,_,h.ra,rfl⟩,?_⟩,upper h.check h.ri h.ra⟩
  · intro i hi a ha
    have hh := entry_pos h.check hi ha
    unfold entry at hh
    exact_mod_cast hh
  rintro _ ⟨i,hi,a,ha,rfl⟩
  exact largest h.check h.ri h.ra hi ha

noncomputable def V (q : Parameters) (i a : ℕ) := q.entry q.updates i a / q.p.scale

theorem V_bounds (h : q.Valid) (hi : i < q.m) (ha : a < q.N) :
    1 ≤ q.V i a ∧ q.V i a ≤ 4294967296 := by
  rw [V,le_div_iff₀ (scale_pos _),one_mul,div_le_iff₀ (scale_pos _)]
  exact entry_bounds h.check hi ha

theorem step (h : q.Valid) (hi : i < q.m) (ha : a < q.N) :
    q.p.aggregate (branch q.d q.m (U q.m) q.V i a) <
    (q.rate/1000:ℝ)*q.V i a^q.p.exponent := by
  have hc := (largest h.check h.ri h.ra hi ha).trans_lt (upper h.check h.ri h.ra)
  have he := entry_pos h.check hi ha
  have hp := scale_pos q.p
  rw [ratio,div_lt_iff₀ (by positivity)] at hc
  have hb : branch q.d q.m (U q.m) q.V i a = fun b =>
      (q.p.scale:ℝ)⁻¹ * branch q.d q.m (U q.m) (q.entry q.updates) i a b := by
    funext b
    simp only [branch,V,div_eq_mul_inv]
    ring
  rw [hb,Mode.aggregate_mul _ _ (by positivity),V,div_eq_inv_mul (q.entry q.updates i a),mul_pow,mul_left_comm (q.rate/1000:ℝ)]
  exact mul_lt_mul_of_pos_left hc (by positivity)

theorem rate_ge_one (h : q.Valid) : 1 ≤ (q.rate:ℝ)/1000 := by
  rw [le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast h.rate

noncomputable def fourthWitness (h : q.Valid) (hp : q.p = .fourth) :
    Witness q.d q.m (q.rate/1000) where
  W := U q.m
  V := q.V
  size := Nat.zero_lt_of_lt h.ri
  rate := rate_ge_one h
  envelope x _ := envelope h.grid x
  lower _ hi _ ha := (V_bounds h hi ha).1
  upper _ hi _ ha := (V_bounds h hi ha).2
  step _ hi _ ha := by
    have hh := (step h hi ha).le
    rw [hp] at hh
    exact hh

noncomputable def peakWitness (h : q.Valid) (hp : q.p = .peak) :
    MaxWitness q.d q.m (q.rate/1000) where
  W := U q.m
  V := q.V
  size := Nat.zero_lt_of_lt h.ri
  rate := rate_ge_one h
  envelope x _ := envelope h.grid x
  lower _ hi _ ha := (V_bounds h hi ha).1
  upper _ hi _ ha := (V_bounds h hi ha).2
  step _ hi _ ha := by
    have hh := (step h hi ha).le
    rw [hp,Mode.exponent,pow_one] at hh
    exact peak_le.mp hh

end Parameters
end EvenPowerDigits.Appendix
