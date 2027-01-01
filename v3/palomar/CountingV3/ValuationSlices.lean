module

public import CountingV3.MixedNorm

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j k s : ℕ}

def slice (k w : ℕ) := (band k).filter (fun m => (5:ℤ)^w ∣ m ∧ ¬(5:ℤ)^(w+1) ∣ m)

theorem slice_sum (k : ℕ) (g : ℤ → ℝ) :
    (∑ w ∈ range k, ∑ m ∈ slice k w, g m) = ∑ m ∈ band k, g m := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨hn,hb⟩ := mem_erase.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hb
  have hd : ¬ (5:ℤ)^k ∣ m := by
    rintro ⟨d,rfl⟩
    have hh : 0 < (5:ℤ)^k := by positivity
    rcases lt_trichotomy d 0 with h|h|h
    · nlinarith [show d ≤ -1 by omega]
    · simp [h] at hn
    · nlinarith [show 1 ≤ d by omega]
  let t := (range k).filter (fun w => (5:ℤ)^w ∣ m)
  have ht : t.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hd
    exact hd (one_dvd _)),by simp⟩⟩
  let w := t.max' ht
  have hw : w ∈ t := max'_mem _ _
  have hw' := mem_range.mp (mem_filter.mp hw).1
  have hh (r : ℕ) : (5:ℤ)^r ∣ m → r ≤ w := by
    intro hr
    by_cases h : r < k
    · exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr h,hr⟩)
    exact False.elim (hd ((pow_dvd_pow _ (by omega : k ≤ r)).trans hr))
  rw [sum_eq_single_of_mem w (mem_range.mpr hw')]
  · exact if_pos ⟨(mem_filter.mp hw).2,fun h => by have := hh _ h; omega⟩
  intro r _ hr
  refine if_neg fun h => ?_
  have := hh _ h.1
  exact h.2 ((pow_dvd_pow _ (by omega : r+1 ≤ w)).trans (mem_filter.mp hw).2)

def slab (k w J B : ℕ) (x : ℝ) (a : R5 i) (ξ : R5 j) :=
  if ¬5 ∣ a.val then
    ∑ m ∈ slice k w, ∑ p ∈ lowerWords i J, productTerm a ξ (-m*B) x p
  else 0

theorem slab_sum (k J B : ℕ) (x : ℝ) (a : R5 i) (ξ : R5 j) :
    shared k J B x a ξ = ∑ w ∈ range k, slab k w J B x a ξ := by
  by_cases ha : ¬5 ∣ a.val
  · simp only [shared,slab,if_pos ha,slice_sum]
  simp only [shared,slab,ha,if_false,sum_const_zero]

def extension (i j k B : ℕ) (x : ℝ) (a : R5 s) (p : ℕ) (m : ℤ) (c : ℤ) :=
  mix k (fun (u : R5 i) (ξ : R5 j) =>
    ∑ v ∈ fiber i c, productTerm (join a u) ξ (-m*B) x (p+10^s*v))

theorem slab_bound (hs : 0 < s) (i j k w J B : ℕ) (x : ℝ) (a : R5 s)
    (ha : ¬5 ∣ a.val) :
    ∃ U : ℕ → ℤ, mix k (fun (u : R5 i) (ξ : R5 j) => slab k w J B x (join a u) ξ) ≤
      ∑ p ∈ lowerWords s J, ∑ m ∈ slice k w, extension i j k B x a p m (U p) := by
  obtain ⟨U,hU⟩ := lower_split hs i J
  have hu (u : R5 i) := val_unit (by omega) ((join_unit hs a u).mpr ha)
  refine ⟨U,?_⟩
  simp only [slab,hu,hU]
  rw [sum_comm (s := lowerWords s J)]
  let F (m : ℤ) (p : ℕ) (u : R5 i) (ξ : R5 j) :=
    ∑ v ∈ fiber i (U p), productTerm (join a u) ξ (-m*B) x (p+10^s*v)
  refine (mix_sum k (slice k w) (fun m u ξ => ∑ p ∈ lowerWords s J, F m p u ξ)).trans ?_
  exact sum_le_sum fun m _ => mix_sum k (lowerWords s J) (F m)

end
end CountingV3.Projected
