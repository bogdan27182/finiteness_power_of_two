import EvenPowerDigits.Appendix.Envelope

namespace EvenPowerDigits.Appendix

open Finset Moment

noncomputable def Mode.aggregate (p : Mode) (f : ℕ → ℝ) : ℝ :=
  match p with
  | .fourth => ∑ b ∈ range 5, f b ^ 4
  | .peak => max (max (max (max (f 0) (f 1)) (f 2)) (f 3)) (f 4)

theorem peak_le {f : ℕ → ℝ} {M : ℝ} : Mode.peak.aggregate f ≤ M ↔ ∀ b < 5, f b ≤ M := by
  simp only [Mode.aggregate,max_le_iff]
  constructor
  · intro h b hb
    interval_cases b <;> tauto
  intro h
  exact ⟨⟨⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩,h 3 (by decide)⟩,h 4 (by decide)⟩

theorem peak_exact (f : ℕ → ℝ) : IsGreatest (f '' Set.Iio 5) (Mode.peak.aggregate f) := by
  constructor
  · simp only [Mode.aggregate]
    have h (x y : ℝ) (hx : x ∈ f '' Set.Iio 5) (hy : y ∈ f '' Set.Iio 5) :
        max x y ∈ f '' Set.Iio 5 := by rcases max_choice x y with h|h <;> rwa [h]
    repeat' apply h
    all_goals exact ⟨_,by simp,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  exact (peak_le.mp le_rfl) b hb

theorem Mode.aggregate_mul (p : Mode) (f : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) :
    p.aggregate (fun b => K*f b) = K^p.exponent*p.aggregate f := by
  cases p with
  | fourth => simp [aggregate,exponent,mul_pow,Finset.mul_sum]
  | peak => simp only [aggregate,exponent,pow_one,mul_max_of_nonneg _ _ hk]

theorem Mode.aggregate_cast (p : Mode) (f : ℕ → ℕ) :
    p.aggregate (fun b => (f b:ℝ)) = p.eval f := by
  cases p <;> simp [aggregate,eval,sum_range_succ,max_assoc]

theorem Mode.root_iff (p : Mode) (x z : ℕ) :
    z ≤ p.root x / S ↔ (z*S)^p.exponent ≤ x := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < S)]
  cases p with
  | fourth =>
    rw [root,Nat.le_sqrt,Nat.le_sqrt,exponent]
    ring_nf
  | peak => simp [root,exponent]

namespace Parameters

variable (q : Parameters) {i a : ℕ}

theorem N_pos : 0 < q.N := by unfold N; positivity

theorem flat_lt (hi : i < q.m) (ha : a < q.N) : i*q.N+a < q.size := by
  have hh := Nat.mul_le_mul_right q.N (show i+1 ≤ q.m from hi)
  rw [Nat.succ_mul] at hh
  unfold size
  omega

theorem weights_eq (x : ℕ) (hx : x < 10*q.m) : q.weights.getD x 0 = W q.m x := by
  simp [weights,Array.getD_eq_getD_getElem?,hx]

def value (n i a : ℕ) := (q.vector q.weights n).getD (i*q.N+a) 0

noncomputable def entry (n i a : ℕ) := (q.value n i a:ℝ)

noncomputable def image (n i a : ℕ) :=
  q.p.aggregate (branch q.d q.m (U q.m) (q.entry n) i a)

noncomputable def ratio (i a : ℕ) :=
  q.image q.updates i a / (q.entry q.updates i a)^q.p.exponent

theorem branch_eq (n : ℕ) (hi : i < q.m) (a b : ℕ) :
    (q.T q.weights (q.vector q.weights n) i a b:ℝ) =
      S*branch q.d q.m (U q.m) (q.entry n) i a b := by
  have hr := Nat.mod_lt a (by decide : 0 < 5)
  have hy : i + q.m*(a%5+5) < 10*q.m := by
    have hh := Nat.mul_le_mul_left q.m (show a%5+5 ≤ 9 by omega)
    omega
  have hx : i + q.m*(a%5) < 10*q.m := by
    have hh := Nat.mul_le_mul_left q.m (show a%5 ≤ 4 by omega)
    omega
  simp only [T,weights_eq _ _ hx,weights_eq _ _ hy,branch,U,entry,value,N,nextIndex,Nat.sub_zero]
  push_cast
  have hs : (0:ℝ) < S := by norm_num [S]
  field_simp

theorem score_eq (n : ℕ) (hi : i < q.m) (ha : a < q.N) :
    (q.score q.weights (q.vector q.weights n) (i*q.N+a):ℝ) =
      (S:ℝ)^q.p.exponent * q.image n i a := by
  rw [score, mul_comm i, Nat.mul_add_div q.N_pos,Nat.div_eq_of_lt ha,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt ha,← Mode.aggregate_cast,image,
    ← Mode.aggregate_mul _ _ (by positivity)]
  exact congrArg q.p.aggregate (funext fun b => q.branch_eq n hi a b)

theorem divisor_eq (i a : ℕ) :
    (q.divisor q.last (i*q.N+a):ℝ) = (S:ℝ)^q.p.exponent * (q.entry q.updates i a)^q.p.exponent := by
  rw [divisor,Nat.cast_pow,Nat.cast_mul,mul_pow]
  rfl

theorem image_nonneg (n : ℕ) (hi : i < q.m) (ha : a < q.N) : 0 ≤ q.image n i a := by
  have hs : (0:ℝ) < S := by norm_num [S]
  exact nonneg_of_mul_nonneg_right ((q.score_eq n hi ha) ▸ Nat.cast_nonneg _) (by positivity)

theorem initial (hi : i < q.m) (ha : a < q.N) : q.value 0 i a = q.seed := by
  simp [value,vector,Array.getD_eq_getD_getElem?,q.flat_lt hi ha]

theorem update (n : ℕ) (hi : i < q.m) (ha : a < q.N) :
    q.value (n+1) i a = ⌊(q.image n i a)^((q.p.exponent:ℝ)⁻¹)⌋₊ := by
  have hs : (0:ℝ) < S := by norm_num [S]
  have hp : (0:ℝ) < q.p.exponent := by cases he : q.p <;> norm_num [Mode.exponent]
  have he := q.image_nonneg n hi ha
  have h : q.value (n+1) i a =
      q.p.root (q.score q.weights (q.vector q.weights n) (i*q.N+a)) / S := by
    simp [value,vector,Array.getD_eq_getD_getElem?,q.flat_lt hi ha]
  rw [h]
  apply eq_of_forall_le_iff
  intro z
  rw [Mode.root_iff,Nat.le_floor_iff (by positivity),
    Real.le_rpow_inv_iff_of_pos (by positivity) he hp,Real.rpow_natCast,
    ← Nat.cast_le (α := ℝ),q.score_eq n hi ha,mul_comm z,Nat.cast_pow,Nat.cast_mul,
    mul_pow,mul_le_mul_iff_right₀ (by positivity)]

end Parameters
end EvenPowerDigits.Appendix
