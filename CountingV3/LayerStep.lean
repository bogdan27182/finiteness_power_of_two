module

public import CountingV3.Layer

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n i r h : ℕ} (S : Shape n)

def part (i r h : ℕ) (v : ℕ) (c : ℤ) (F : R5 (i+h) → ℝ)
    (x y : ℝ) (a b : R5 i) (u : R5 r) (q : R5 h) :=
  ∑ w ∈ fiber r c, phi (i+r) x (lo (i+r)
    (S.f (v+10^i*(w:R5 n)) (a.val+10^i*(u.val:R5 n)))) *
    (F (lo (i+h) (S.m (v+10^i*(w:R5 n)) (b.val+10^i*(q.val:R5 n)))) *
    phi (i+h) y (lo (i+h) (S.g (v+10^i*(w:R5 n)) (b.val+10^i*(q.val:R5 n))
      (a.val+10^i*(u.val:R5 n)))))

theorem part_expands (hn : 0 < n) (hv : S.valid) (hr : i+r ≤ n) (hh : h ≤ r)
    {F : R5 (i+h) → ℝ} {M : R5 i → ℝ} {P : (R5 h → ℝ) → Prop}
    (hf : ∀ z, 0 ≤ F z) (hm : ∀ z, 0 ≤ M z) (hl : Layer F M P)
    (v : ℕ) (c : ℤ) (x y : ℝ) (a b : R5 i)
    (he : ∀ G, P G → ∀ c x y,
      Expands ((S.next (10^i) v b.val a.val).value r h c G x y) 1) :
    Expands (S.part i r h v c F x y a b)
      (phi i x (lo i (S.f v a.val)) *
        (M (lo i (S.m v b.val)) * phi i y (lo i (S.g v b.val a.val)))) := by
  have hh' : i+h ≤ n := by omega
  let T := S.next (10^i) v b.val a.val
  let p := S.f v a.val
  let d := S.m v b.val
  let z := S.g v b.val a.val
  obtain ⟨l,w,G,hw,hg,hq,hG,hP⟩ := hl (lo (i+h) d)
  rw [lo_comp hh' (by omega)] at hg
  let A (t : Fin (2^i)) := weight i r t (initArg i r x p)
  let Y (t : Fin (2^i)) := branch i r t (initArg i r x p)
  let B (t : Fin (2^i)) := weight i h t (initArg i h y z)
  let Z (t : Fin (2^i)) := branch i h t (initArg i h y z)
  have hA (t) : 0 ≤ A t := weight_nonneg ..
  have hB (t) : 0 ≤ B t := weight_nonneg ..
  have h₁ : ∑ t, A t = phi i x (lo i p) := by
    unfold A
    rw [Fin.sum_univ_eq_sum_range (fun j => weight i r j _),lo_cost hr]
  have h₂ : ∑ t, B t = phi i y (lo i z) := by
    unfold B
    rw [Fin.sum_univ_eq_sum_range (fun j => weight i h j _),lo_cost hh']
  let g (t j m) := T.value r h c (G m) (Y t) (Z j)
  let H (t j) (u : R5 r) (q : R5 h) := ∑ m, w m * g t j m u q
  have hH (t j u q) : 0 ≤ H t j u q :=
    sum_nonneg fun m _ => mul_nonneg (hw m) (T.value_nn (hG m) ..)
  have h₃ (t j) : Expands (H t j) (M (lo i d)) := by
    simpa only [one_mul] using branch_sum (H t j) w (g t j) zero_le_one hw hg
      (fun u q => ⟨hH t j u q,le_rfl⟩) (fun m => he _ (hP m) ..)
  let J (t) (u : R5 r) (q : R5 h) := ∑ j, B j * H t j u q
  have h₄ (t) : Expands (J t) (M (lo i d) * phi i y (lo i z)) :=
    branch_sum _ B (H t) (hm _) hB h₂.le
      (fun u q => ⟨sum_nonneg fun j _ => mul_nonneg (hB j) (hH ..),le_rfl⟩) (h₃ t)
  rw [mul_comm (phi i x _)]
  refine branch_sum _ A J (mul_nonneg (hm _) (pos ..)) hA h₁.le ?_ h₄
  intro u q
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (pos ..) (mul_nonneg (hf _) (pos ..)),?_⟩
  let f₁ (t : Fin (2^i)) (w : ℕ) := phi r (Y t) (lo r (T.f w u.val))
  let f₂ (j : Fin (2^i)) (w : ℕ) := phi h (Z j) (lo h (T.g w q.val u.val))
  let f₃ (m : Fin l) (w : ℕ) := G m (lo h (T.m w q.val))
  refine le_trans ?_ (reorder (fiber r c) A B w f₁ f₂ f₃).le
  refine sum_le_sum fun W _ => ?_
  obtain ⟨e₁,e₂,e₃⟩ := S.positions hn hv (10^i) v b.val a.val W q.val u.val
  rw [e₁,e₂,e₃,lo_phi hr,lo_phi hh',lo_join hh']
  unfold A B f₁ f₂ Y Z
  rw [Fin.sum_univ_eq_sum_range (fun t => weight i r t (initArg i r x p) *
      phi r (branch i r t (initArg i r x p)) (lo r (T.f W u.val))),
    Fin.sum_univ_eq_sum_range (fun j => weight i h j (initArg i h y z) *
      phi h (branch i h j (initArg i h y z)) (lo h (T.g W q.val u.val)))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hq (lo h (T.m W q.val)))
    (sum_nonneg fun _ _ => mul_nonneg (weight_nonneg ..) (pos ..)))
      (sum_nonneg fun _ _ => mul_nonneg (weight_nonneg ..) (pos ..))

end
end CountingV3.Projected.Shape
