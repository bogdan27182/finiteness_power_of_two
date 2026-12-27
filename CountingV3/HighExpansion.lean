module

public import CountingV3.HighMixture

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {s r k w h : ℕ} {D : ℝ} {U : R5 k → ℝ}

theorem upper_splits (he : s+w = k) (hw : w < k) (hj : k+h ≤ s+r)
    (hu : ∀ d, 0 ≤ U d) (hd : 1 ≤ D) (hh : Upper k h U D) :
    Splits s r (k+h) k w U D := by
  intro B hb x a ha p hp m hm c
  rw [Nat.add_sub_cancel_left]
  let d := lowD (s+r) (k+h) B p m
  let d₀ := lowD (s+r) k B p m
  have hd' : first k h d = d₀ := first_D ..
  obtain ⟨L,hL,hF⟩ := high_identity he hw hj hm hb p a
  obtain ⟨n,F,q,hq,hq',hf,hg⟩ := hh d
  rw [hd'] at hq'
  let P := (a.val:R5 (s+r)) * (p:R5 (s+r))
  let Q := 2^(k+h)*d*(a.val:R5 (k+h))
  let A (i : Fin (2^s)) := weight s r i (x+P.val)
  let Y (i : Fin (2^s)) := branch s r i (x+P.val)
  let Z (l : Fin (2^k)) := weight k h l (0+Q.val)
  let W (l : Fin (2^k)) := branch k h l (0+Q.val)
  let H := phi k 0 (2^(k+h)*(a.val:R5 k)*d₀)
  let g (i : Fin (2^s)) (l : Fin (2^k)) (t : Fin n) :=
    innerSum s r k h a p L c (F t) (Y i) (W l)
  have hA (i) : 0 ≤ A i := weight_nonneg ..
  have hZ (l) : 0 ≤ Z l := weight_nonneg ..
  have h₁ : ∑ i, A i = phi s x (a*p) := by
    unfold A
    rw [Fin.sum_univ_eq_sum_range (fun i => weight s r i (x+P.val)),cost_increment]
    unfold P
    rw [map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
  have h₂ : ∑ l, Z l = H := by
    unfold Z H Q
    rw [Fin.sum_univ_eq_sum_range (fun i => weight k h i _),cost_increment,
      map_mul,map_mul,map_pow,map_ofNat,map_natCast,hd',mul_right_comm]
  have ht (i l t u b) : 0 ≤ g i l t u b := inner_nn (hq t).2 ..
  let G (i l) (u : R5 r) (b : R5 h) := ∑ t, q t*g i l t u b
  have hG (i l u b) : 0 ≤ G i l u b := sum_nonneg fun t _ => mul_nonneg (hq t).1 (ht ..)
  have hn : 0 ≤ D*U d₀ := mul_nonneg (by positivity) (hu _)
  have h₃ : 0 ≤ H := pos ..
  have h₄ (i l) : Expands (G i l) (D * U d₀) :=
    branch_sum _ q (g i l) (by positivity) (fun t => (hq t).1) hq'
      (fun u b => ⟨hG ..,le_rfl⟩) (fun t => hg t s r (by omega) (by omega) a ha p hp L hL c _ _)
  let J (i) (u : R5 r) (b : R5 h) := ∑ l, Z l*G i l u b
  have h₅ (i) : Expands (J i) (D * U d₀ * H) :=
    branch_sum _ Z (G i) hn hZ h₂.le
      (fun u b => ⟨sum_nonneg fun l _ => mul_nonneg (hZ l) (hG ..),le_rfl⟩) (h₄ i)
  rw [show D * (phi s x (a*p) * headCost (k+h) U a d₀) =
    D * U d₀ * H * phi s x (a*p) by unfold headCost H; ring]
  refine branch_sum _ A J (mul_nonneg hn h₃) hA h₁.le ?_ h₅
  intro u b
  refine ⟨sum_nonneg fun _ _ => term_nn ..,?_⟩
  let f₁ (i : Fin (2^s)) (v : ℕ) :=
    phi r (Y i) (reduce s r (fArg a.val p (10^s) v u.val))
  let f₂ (l : Fin (2^k)) (v : ℕ) :=
    phi h (W l) (reduce k h (2^h*gArg a.val p (10^s) L v b.val u.val))
  let f₃ (t : Fin n) (v : ℕ) :=
    F t (reduce k h (2^h*mArg p (10^s) L v b.val))
  refine le_trans ?_ (reorder (fiber r c) A Z q f₁ f₂ f₃).le
  refine sum_le_sum fun v hv => ?_
  have hi := hf _ _ (hF v b u).1
  change phi (s+r) x (join a u * ↑(p+10^s*v)) *
      (supFT (k+h) (shifted s r k h B p v m b) * phi (k+h) 0
      (2^(k+h)*reflected s r k h B p v m b*(↑(join a u).val:R5 (k+h)))) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (pos ..)) (pos ..)).trans ?_
  rw [first_branch,(hF v b u).2,lift_increment,lift_increment]
  unfold f₁ f₂ A Y W Z
  rw [Fin.sum_univ_eq_sum_range (fun i => weight s r i (x+P.val) *
      phi r (branch s r i (x+P.val)) (reduce s r (fArg a.val p (10^s) v u.val))),
    Fin.sum_univ_eq_sum_range (fun l => weight k h l (0+Q.val) *
      phi h (branch k h l (0+Q.val)) (reduce k h (2^h*gArg a.val p (10^s) L v b.val u.val)))]

/-- The joint coefficient construction uses one array for the lower masses
and for the upper coefficient majorants. -/
def Tables (M : ℕ) (D : ℝ) :=
  ∀ k h : ℕ, 0 < k → ∃ U : R5 k → ℝ, (∀ d, 0 ≤ U d) ∧
    (∀ w < k, ∀ s, s+w = k → Cover M s (k+h) w U D) ∧
    (h = 0 → ∀ d, supFT k d ≤ U d) ∧ (0 < h → Upper k h U D)

theorem bands_of_tables {M : ℕ} (hd : 1 ≤ D) (t : Tables M D) : Bands M D := by
  intro k j hk hj
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨U,hu,hc,h₀,hh⟩ := t k h hk
  refine ⟨U,hu,fun e => h₀ (by omega),fun w hw s hs => ⟨hc w hw s hs,?_⟩⟩
  intro h' r h₁ _
  exact upper_splits hs hw h₁ hu hd (hh (by omega))

end
end CountingV3.Projected
