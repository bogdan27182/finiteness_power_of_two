module

public import CountingV3.ThreeFactors

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s : ℕ} {f g : R5 s → ℝ} {p q : ℝ}

theorem order (hp : 0 < p) (h : p ≤ q) (hf : ∀ a, 0 ≤ f a) : N p f ≤ N q f := by
  have hq := hp.trans_le h
  have hu : 1 ≤ q/p := (one_le_div hp).mpr h
  have hh := (convexOn_rpow hu).map_sum_le (t := univ)
    (w := fun _ => 1/(5:ℝ)^s) (p := fun i => f i ^ p) (by intros; positivity)
    (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,
        div_self (by positivity)]) (fun i _ => Real.rpow_nonneg (hf i) _)
  have he (i) : (f i ^ p)^(q/p) = f i ^ q := by
    rw [← Real.rpow_mul (hf i),mul_div_cancel₀ _ hp.ne']
  simp only [smul_eq_mul,one_div,inv_mul_eq_div,← sum_div,he] at hh
  rw [← Real.rpow_le_rpow_iff (nn p hf) (nn q hf) hq,N_pow hq hf,
    show (N p f)^q = ((N p f)^p)^(q/p) by rw [← Real.rpow_mul (nn p hf),mul_div_cancel₀ _ hp.ne'],
    N_pow hp hf]
  exact hh

def orderA : ℝ := 166/43
theorem listed_order {b u v : ℝ} (h : listed b u v) : orderA ≤ u := by
  rcases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> norm_num [orderA]

theorem square_N (hf : ∀ a, 0 ≤ f a) (_hp : 0 < p) :
    N (p/2) (fun i => (f i)^2) = (N p f)^2 := by
  unfold N
  have he (i) : ((f i)^2)^(p/2) = (f i)^p := by
    rw [← Real.rpow_two,← Real.rpow_mul (hf i),mul_div_cancel₀ _ (by norm_num)]
  simp_rw [he]
  rw [← Real.rpow_mul_natCast (av_nonneg fun i => rpow_nonneg (hf i) _),Nat.cast_ofNat,
    show 1/p*2 = 1/(p/2) by ring]

theorem product_N (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    N 2 (fun i => f i*g i) ≤ N orderA f * N 4.15 g := by
  have hc : Real.HolderConjugate (orderA/2) (4.15/2) :=
    Real.holderConjugate_iff.mpr (by norm_num [orderA])
  rw [N_sq (fun i => mul_nonneg (hf i) (hg i)) (mul_nonneg (nn _ hf) (nn _ hg)),mul_pow,
    ← square_N hf (by norm_num [orderA] : 0 < orderA),← square_N hg (by norm_num : (0:ℝ)<4.15)]
  simp_rw [mul_pow]
  exact Slope.holder hc (fun i => sq_nonneg _) (fun i => sq_nonneg _)

def allA (s J : ℕ) (x : ℝ) (a : R5 s) :=
  if ¬5 ∣ a.val then ∑ p ∈ lowerWords s J, phi s x (a*p) else 0

theorem all_nn (s J : ℕ) (x : ℝ) (a : R5 s) : 0 ≤ allA s J x a := by
  unfold allA; split
  · exact sum_nonneg fun _ _ => pos ..
  exact le_rfl

theorem all_growth (G : PairGrid.Classes) (data : LiftData) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s J x, N orderA (allA s J x) ≤ B*3.95541^s := by
  have he (i) := ordinary_growth data (by linarith only [(listed_range (G.params i)).1] : 1 ≤ G.b i)
    (G.grid i) (listed_range (G.params i)).2.2 (rates (G.params i))
  choose B hB h using he
  have hp : 1 ≤ orderA := by norm_num [orderA]
  have hp' := zero_lt_one.trans_le hp
  refine ⟨∑ i, B i,(hB 0).trans (single_le_sum (f := B)
    (fun i _ => zero_le_one.trans (hB i)) (mem_univ _)),fun s J x => ?_⟩
  have hh (a) : allA s J x a ≤ ∑ i, Z (G.S i) s J x a := by
    obtain ⟨i,hi⟩ := G.cover a.val
    refine le_trans ?_ (single_le_sum (f := fun i => Z (G.S i) s J x a)
      (fun _ _ => Z_nn ..) (mem_univ i))
    simp only [allA,Z,Slope.good,hi,and_true,le_refl]
  rw [sum_mul]
  refine (N_mono hp' (all_nn s J x) hh).trans ((N_sum hp _ (fun i => Z (G.S i) s J x)
    (fun _ _ _ => Z_nn ..)).trans ?_)
  exact sum_le_sum fun i _ => (order hp' (listed_order (G.params i)) (Z_nn _ _ _ _)).trans (h i s J x)

end
end CountingV3.Projected
