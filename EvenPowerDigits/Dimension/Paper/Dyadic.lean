module

public import EvenPowerDigits.Dimension.Paper.Smoothing

@[expose] public section


namespace EvenPowerDigits.Dim.Paper

noncomputable section

open Finset Real
open scoped Pointwise Classical

def edge (i : ℕ) := ((2:ℝ)^i)⁻¹

theorem edge_pos (i : ℕ) : 0 < edge i := by unfold edge;positivity

theorem edge_step (i : ℕ) : edge i = 2*edge (i+1) := by
  unfold edge
  rw [pow_succ]
  field_simp

variable {G : Type*} [Fintype G] [DecidableEq G] {f : G → ℝ} {a : ℝ} {q : ℕ}

def bin (f : G → ℝ) (i : ℕ) :=
  univ.filter fun z => edge (i+1) < f z ∧ f z ≤ 2*edge (i+1)

def tiny (f : G → ℝ) (t : ℝ) := univ.filter fun z => f z ≤ t

def piece (f : G → ℝ) (K : ℕ) : ℕ → G → ℝ
  | 0 => restrict (tiny f (edge K)) f
  | i+1 => restrict (bin f i) f

omit [DecidableEq G] in
theorem bin_mem {i : ℕ} {x : G} :
    x ∈ bin f i ↔ edge (i+1) < f x ∧ f x ≤ 2 * edge (i+1) := by simp [bin]

theorem piece_nonneg (hf : ∀ x, 0 ≤ f x) (K i : ℕ) (x : G) : 0 ≤ piece f K i x := by
  cases i <;> exact restrict_nonneg _ hf _

theorem dyadic_sum (hu : ∀ x, f x ≤ 1) (K : ℕ) (x : G) :
    ∑ i ∈ range (K+1), piece f K i x = f x := by
  have he (k : ℕ) :
      ∑ i ∈ range k, restrict (bin f i) f x + restrict (tiny f (edge k)) f x = f x := by
    induction k with
    | zero => simp [restrict,tiny,edge,hu x]
    | succ k ih =>
      rw [sum_range_succ,add_assoc]
      refine Eq.trans ?_ ih
      congr 1
      have hh := edge_pos (k+1)
      simp only [restrict,bin_mem,tiny,mem_filter,mem_univ,true_and,edge_step k]
      rcases le_or_gt (f x) (edge (k+1)) with h|h
      · simp [h,h.not_gt,show f x ≤ 2*edge (k+1) by linarith]
      simp [h,h.not_ge]
  rw [sum_range_succ']
  exact he K

variable [AddCommGroup G] {B : Finset G}

theorem pieces_smooth (hu : ∀ x, f x ≤ 1) (K : ℕ) (B : Finset G) (z : G) :
    ∑ i ∈ range (K+1), smooth B (piece f K i) z = smooth B f z := by
  unfold smooth convolution
  rw [← sum_div,sum_comm]
  simp_rw [dyadic_sum hu]

theorem large_piece (hq : 2 ≤ q) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (K : ℕ) (B : Finset G) :
    ∃ i ∈ range (K+1),
      powerSum q (smooth B f) ≤ ((K+1:ℕ):ℝ)^q * powerSum q (smooth B (piece f K i)) := by
  obtain ⟨i,hi,hmax⟩ := (range (K+1)).exists_max_image
    (fun i => powerSum q (smooth B (piece f K i))) (nonempty_range_iff.mpr (by omega))
  refine ⟨i,hi,?_⟩
  have hh := uniform_moment hq _ (fun j => smooth B (piece f K j))
    (fun j _ => smooth_nonneg B (piece_nonneg hf K j)) _ hmax
  simpa only [pieces_smooth hu,card_range,powerSum] using hh

end
end EvenPowerDigits.Dim.Paper
