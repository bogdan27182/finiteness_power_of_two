import EvenPowerDigits.PhiBounds
import EvenPowerDigits.Completion

/-! Soundness of the fourth-moment checks. -/

namespace EvenPowerDigits.Moment

open Finset Certificate

noncomputable def wt (W : ℕ → ℕ) (x : ℕ) := (W x:ℝ) / denom
noncomputable def vec (d : ℕ) (V : ℕ → ℕ) (i a : ℕ) := (V (i*5^(d+1)+a):ℝ)

def intBranch (d m : ℕ) (W V : ℕ → ℕ) (i a : ℕ) :=
  let x := i + m * (a%5)
  let y := i + m * (a%5+5)
  term V (5^(d+1)) (5^d) x y (W x) (W y) a

theorem branch_eq (d m : ℕ) (W V : ℕ → ℕ) (i a b : ℕ) :
    branch d m (wt W) (vec d V) i a b =
    (intBranch d m W V i a b:ℝ) / denom := by
  simp only [branch,wt,vec,intBranch,term,idx,nextIndex]
  push_cast
  ring

theorem five_eq (f : ℕ → ℕ) :
    (five f : ℝ) = ∑ b ∈ range 5, (f b:ℝ)^4 := by
  simp [five,sum_range_succ]

theorem row_spec {d m rate k : ℕ} {W V : ℕ → ℕ}
    (hs : m*5^(d+1) ≤ 2^k)
    (hc : allRows (checkV W V m (5^(d+1)) (5^d) rate) k 0 = true)
    (i a : ℕ) (hi : i < m) (ha : a < 5^(d+1)) :
    1 ≤ vec d V i a ∧ vec d V i a ≤ 4294967296 ∧
    ∑ b ∈ range 5, branch d m (wt W) (vec d V) i a b ^ 4 ≤
      ((rate:ℝ)/100) * vec d V i a ^ 4 := by
  let N := 5^(d+1)
  have hl : i*N+a < m*N := by
    have hh := Nat.mul_le_mul_right N (show i+1 ≤ m from hi)
    rw [add_mul,one_mul] at hh
    change a < N at ha
    omega
  have hh := allRows_spec hc (i*N+a) (by simp) (by simpa using hl.trans_le hs)
  have hi' : (i*N+a)/5^(d+1) = i := by
    change (i*N+a)/N = i
    rw [mul_comm i, Nat.mul_add_div (by unfold N; positivity),Nat.div_eq_of_lt ha,add_zero]
  have ha' : (i*N+a)%5^(d+1) = a := by
    change (i*N+a)%N = a
    rw [mul_comm i, Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  change i*N+a < m*5^(d+1) at hl
  simp only [checkV, if_pos hl, hi', ha', Bool.and_eq_true, Nat.ble_eq] at hh
  obtain ⟨⟨h1,h2⟩,h3⟩ := hh
  have h : (100:ℝ) * (five (intBranch d m W V i a) : ℝ) ≤
      rate * ((denom:ℝ) * vec d V i a)^4 := by
    unfold vec
    exact_mod_cast h3
  refine ⟨by unfold vec; exact_mod_cast h1,by unfold vec; exact_mod_cast h2,?_⟩
  simp_rw [branch_eq, div_pow, ← sum_div, ← five_eq]
  have hd : (0:ℝ) < denom := by norm_num [denom]
  field_simp
  linarith

noncomputable def of_check {d m step pad rate n k : ℕ} {W V : ℕ → ℕ}
    (hm : 0 < m) (hr : 100 ≤ rate)
    (hgrid : 10*m*step = 4000) (hstep : step ≤ 10)
    (hpad : 3/1000000 + 256*((step:ℝ)/8000)^2 ≤ pad / (denom:ℝ))
    (hsize : 10*m ≤ 2^n) (hw : allRows (checkW W m step pad) n 0 = true)
    (hs : m*5^(d+1) ≤ 2^k)
    (hv : allRows (checkV W V m (5^(d+1)) (5^d) rate) k 0 = true) :
    Witness d m (rate/100) where
  W := wt W
  V := vec d V
  size := hm
  rate := by rw [le_div_iff₀ (by norm_num),one_mul]; exact_mod_cast hr
  envelope := envelope hgrid hstep hpad hsize hw
  lower i hi a ha := (row_spec hs hv i a hi ha).1
  upper i hi a ha := (row_spec hs hv i a hi ha).2.1
  step i hi a ha := (row_spec hs hv i a hi ha).2.2

theorem cancel {d m : ℕ} {ρ : ℝ} (p : Witness d m ρ)
    (hw : ∀ j u, (f j u : ℝ) ≤ 4294967296 * 2.500012^j) :
    ClassCancellation ((ρ / 2.500012) ^ (1/4:ℝ)) := by
  have hr := lt_of_lt_of_le zero_lt_one p.rate
  exact class_of_quadratic (by positivity)
    (quadratic_of_fourth hr hw (coset_of_fourth hr (fourth_of_witness p)))

end EvenPowerDigits.Moment
