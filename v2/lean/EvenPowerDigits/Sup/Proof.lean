import EvenPowerDigits.MomentProof
import EvenPowerDigits.Sup.Certificate

/-! Interpretation of the kernel-checked inequalities in the supremum norm. -/

namespace EvenPowerDigits.Moment

structure MaxWitness (d m : ℕ) (Λ : ℝ) where
  W : ℕ → ℝ
  V : ℕ → ℕ → ℝ
  size : 0 < m
  rate : 1 ≤ Λ
  envelope : ∀ x < 10*m, ∀ t : ℝ, cell (10*m) x t → |phi t| ≤ W x
  lower : ∀ i < m, ∀ a < 5^(d+1), 1 ≤ V i a
  upper : ∀ i < m, ∀ a < 5^(d+1), V i a ≤ 4294967296
  step : ∀ i < m, ∀ a < 5^(d+1), ∀ b < 5, branch d m W V i a b ≤ Λ * V i a

namespace Sup

theorem le_peak (f : ℕ → ℕ) {b : ℕ} (hb : b < 5) : f b ≤ peak f := by
  unfold peak
  interval_cases b <;> simp only [le_max_iff] <;> tauto

theorem row_spec {W V : ℕ → ℕ} (hc : Certificate.allRows (check W V) 20 0 = true)
    (i a : ℕ) (hi : i < 10) (ha : a < 5^(6+1)) :
    1 ≤ vec 6 V i a ∧ vec 6 V i a ≤ 4294967296 ∧
    ∀ b < 5, branch 6 10 (wt W) (vec 6 V) i a b ≤ 1.001 * vec 6 V i a := by
  change a < 78125 at ha
  have hl : i*78125+a < 781250 := by omega
  have hh := Certificate.allRows_spec hc (i*78125+a) (by simp) (by norm_num; omega)
  simp only [check, if_pos hl, show (i*78125+a)/78125 = i by omega,
    show (i*78125+a)%78125 = a by omega, Bool.and_eq_true, Nat.ble_eq] at hh
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hh
  refine ⟨by unfold vec; exact_mod_cast h₁,by unfold vec; exact_mod_cast h₂,?_⟩
  intro b hb
  have hn := (Nat.mul_le_mul_left 1000 (le_peak (intBranch 6 10 W V i a) hb)).trans h₃
  have h : (1000:ℝ) * intBranch 6 10 W V i a b ≤ 1001 * ((denom:ℝ) * vec 6 V i a) := by
    unfold vec
    exact_mod_cast hn
  rw [branch_eq]
  norm_num only [denom,Nat.cast_ofNat] at h ⊢
  linarith only [h]

theorem envelope_100 {W : ℕ → ℕ}
    (hw : Certificate.allRows (checkW (fun x => W (x/40)) 400 1 7) 12 0 = true)
    (i : ℕ) (hi : i < 10*10) (t : ℝ) (ht : cell (10*10) i t) :
    |phi t| ≤ wt W i := by
  unfold cell at ht
  norm_num at ht
  obtain ⟨j,hj,hc⟩ := locate (m := 40) (t := 100*t-i) (by decide)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hh : cell (10*400) (40*i+j) t := by
    unfold cell at hc ⊢
    push_cast at hc ⊢
    constructor <;> linarith [hc.1,hc.2]
  have h := envelope (by decide) (by decide) (by norm_num [denom]) (by decide) hw
    (40*i+j) (by omega) t hh
  rwa [show (40*i+j)/40 = i by omega] at h

noncomputable def witness : MaxWitness 6 10 1.001 where
  W := wt W
  V := vec 6 V
  size := by decide
  rate := by norm_num
  envelope := envelope_100 (W := W) weights_checked
  lower i hi a ha := (row_spec (W := W) (V := V) vector_checked i a hi ha).1
  upper i hi a ha := (row_spec (W := W) (V := V) vector_checked i a hi ha).2.1
  step i hi a ha := (row_spec (W := W) (V := V) vector_checked i a hi ha).2.2

end Sup
end EvenPowerDigits.Moment
