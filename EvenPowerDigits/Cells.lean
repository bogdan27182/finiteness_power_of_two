module

public import EvenPowerDigits.Coset

@[expose] public section


/-! Integer indices for the transfer. The depth is d+1, the number of
intervals is m, and the residue of the incoming frequency is a. -/

namespace EvenPowerDigits.Moment

open Finset

def cell (m i : ℕ) (t : ℝ) : Prop := (i:ℝ) ≤ m*t ∧ m*t ≤ i+1

theorem locate {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i < m, cell m i t := by
  let i := min ⌊m*t⌋₊ (m-1)
  have hlo : (i:ℝ) ≤ (m:ℝ)*t :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg (by positivity) ht.1))
  refine ⟨i,by unfold i; omega,hlo,?_⟩
  rcases le_total ⌊m*t⌋₊ (m-1) with h|h
  · rw [show i = ⌊m*t⌋₊ from min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · have hh : (i:ℝ)+1 = m := by exact_mod_cast (show i+1 = m by unfold i; omega)
    rw [hh]
    exact mul_le_of_le_one_right (by positivity) ht.2

theorem child_cell {m i z : ℕ} {t : ℝ} (ht : cell m i t) (hi : i < m) (hz : z < 10) :
    let x := i+m*z
    x < 10*m ∧ x/10 < m ∧ cell (10*m) x (translate z t) ∧
      cell m (x/10) (translate z t) := by
  intro x
  have hb : x < 10*m := by
    have := Nat.mul_le_mul_left m (show z ≤ 9 by omega)
    unfold x
    omega
  have h : cell (10*m) x (translate z t) := by
    unfold cell translate x
    push_cast
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨hb,by omega,h,?_⟩
  have hlo : 10*((x/10:ℕ):ℝ) ≤ x := by exact_mod_cast (show 10*(x/10) ≤ x by omega)
  have hhi : (x:ℝ)+1 ≤ 10*(((x/10:ℕ):ℝ)+1) := by
    exact_mod_cast (show x+1 ≤ 10*(x/10+1) by omega)
  unfold cell at h ⊢
  push_cast at h
  constructor <;> linarith [h.1,h.2]

def nextIndex (d a b u : ℕ) :=
  let N := 5^(d+1)
  ((N+1)/2 * (a/5 + 5^d*b + N - u)) % N

theorem next_lt (d a b u : ℕ) : nextIndex d a b u < 5^(d+1) :=
  Nat.mod_lt _ (by positivity)

theorem next_congr (d a b : ℕ) {u : ℕ} (hu : u ≤ 1) :
    10*(nextIndex d a b u : ℤ) + ((a%5:ℕ):ℤ) + 5*u ≡
      (a:ℤ)+5^(d+1)*b [ZMOD 5^(d+1+1)] := by
  let N := 5^(d+1)
  let k := a/5 + 5^d*b + N - u
  have hN : 0 < N := by unfold N; positivity
  have hk : (k:ℤ) = ((a/5:ℕ):ℤ) + 5^d*b + (N:ℤ) - u := by
    unfold k
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have he : 2*(((N+1)/2:ℕ):ℤ) = (N:ℤ)+1 := by
    obtain ⟨s,hs⟩ := (show Odd N from (by decide : Odd (5:ℕ)).pow)
    omega
  have hc : (nextIndex d a b u : ℤ) ≡ (((N+1)/2:ℕ):ℤ)*k [ZMOD (N:ℤ)] := by
    exact_mod_cast Nat.mod_modEq ((N+1)/2*k) N
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hc
  have ha : ((a%5:ℕ):ℤ)+5*((a/5:ℕ):ℤ) = a := by omega
  have hN' : (N:ℤ) = 5^(d+1) := by unfold N; push_cast; rfl
  apply Int.modEq_iff_dvd.mpr
  refine ⟨2*t-k-1,?_⟩
  rw [pow_succ _ (d+1), ← hN']
  have hn : (N:ℤ) = 5^d * 5 := hN'.trans (pow_succ _ d)
  linear_combination 10*ht - 5*(k:ℤ)*he - 5*hk - ha + (b:ℤ)*hn

def bucket (a : ℕ → ℤ) (d x : ℕ) := ((a x) % 5^d).toNat

theorem bucket_lt (a : ℕ → ℤ) (d x : ℕ) : bucket a d x < 5^d :=
  (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr (by
    push_cast; exact Int.emod_lt_of_pos _ (by positivity))

theorem bucket_congr (a : ℕ → ℤ) (d x : ℕ) :
    a x ≡ (bucket a d x : ℤ) [ZMOD 5^d] := by
  unfold bucket
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact (Int.mod_modEq _ _).symm

theorem split_lift {d r : ℕ} {S : Finset ℕ} {a : ℕ → ℤ}
    (h : ∀ x ∈ S, a x ≡ r [ZMOD 5^d]) :
    ∃ f : ℕ → ℕ, (∀ x ∈ S, f x ∈ range 5) ∧
      ∀ x ∈ S, a x ≡ (r:ℤ) + 5^d * f x [ZMOD 5^(d+1)] := by
  let y := fun x => (a x-r)/5^d
  refine ⟨bucket y 1, fun x _ => mem_range.mpr (by simpa using bucket_lt y 1 x), ?_⟩
  intro x hx
  have he : (r:ℤ) + 5^d * y x = a x := by
    unfold y
    rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (h x hx).symm)]
    ring
  have hc : (5:ℤ)^d*y x ≡ 5^d*bucket y 1 x [ZMOD 5^d*5] := by
    have h' : y x ≡ (bucket y 1 x : ℤ) [ZMOD 5] := by simpa using bucket_congr y 1 x
    exact h'.mul_left'
  rw [pow_succ]
  simpa only [he] using hc.add_left (r:ℤ)

end EvenPowerDigits.Moment
