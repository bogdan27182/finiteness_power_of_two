module

public import CountingV3.LawPowers

@[expose] public section


namespace CountingV3.Projected.Law
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

open Shape Weighted
variable (A : Alphabet) {t : ℕ}

def offset (c : ℤ) : Alphabet :=
  { A with val := fun v => A.val v + (10^A.m-1)*c }

theorem offset_val (c : ℤ) (ht : A.m ∣ t) (v : ℕ) :
    (offset A c).valAt t v = A.valAt t v + (10^t-1)*c := by
  obtain ⟨n,rfl⟩ := ht
  have he (n v : ℕ) : (offset A c).ix n v = A.ix n v + (10^(A.m*n)-1)*c := by
    induction n generalizing v with
    | zero => simp [Alphabet.ix]
    | succ n ih =>
      rw [Alphabet.ix,Alphabet.ix,ih]
      change A.val (A.digit v) + (10^A.m-1)*c +
        10^A.m*(A.ix n (v/A.size) + (10^(A.m*n)-1)*c) = _
      rw [Nat.mul_succ,pow_add]
      ring
  change (offset A c).ix (A.m*n/A.m) v = A.ix (A.m*n/A.m) v + _
  rw [Nat.mul_div_cancel_left _ A.mp,he]

theorem offset_w (c : ℤ) (t : ℕ) : (offset A c).W t = A.W t := by
  funext v
  change (offset A c).muls _ (t/A.m) v = A.muls _ (t/A.m) v
  generalize t/A.m = n
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [Alphabet.muls,Alphabet.muls,ih]; rfl

theorem offset_shift (hA : ∀ c, (offset A c).LowCore) (ht : A.m ∣ t) :
    (ofAlphabet A t).Shift A.m t := by
  intro c
  refine ⟨offset A c,rfl,hA c,fun z hz => ?_⟩
  rw [distribution,offset_w]
  change (∑ v ∈ (range (A.count t)).filter (fun v => target t (A.valAt t v-c) z),
    A.W t v) ≤ ∑ v ∈ (keptWords (offset A c) t).filter
    (fun v => ((offset A c).valAt t v:R5 t) = z), A.W t v
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => A.W_nn ..)
  intro v hv
  obtain ⟨hv,hd,he⟩ := mem_filter.mp hv
  have hh : ((offset A c).valAt t v:R5 t) = z := by
    rw [offset_val A c ht,← he]
    push_cast
    rw [ten]
    ring
  refine mem_filter.mpr ⟨?_,hh⟩
  unfold keptWords
  split
  · rename_i h
    subst t
    simp [Alphabet.count] at hv
    simp [show v = 0 by omega]
  rename_i h
  have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero h) ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,Or.inr ?_⟩
  · rw [offset_val A c ht,sub_zero,show A.valAt t v + (10^t-1)*c =
        A.valAt t v-c + 10^t*c by ring]
    exact dvd_add hd (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by norm_num) _) _)
  intro h₅
  have hh' : (5:ℤ)^A.m ∣ (offset A c).valAt t v := h₅
  have he₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((offset A c).valAt t v) (5^A.m)).mpr
    (by simpa using hh')
  have hz' := hz.map (cut hm)
  rw [← hh,map_intCast,he₀] at hz'
  have hn := A.mp
  have : Fact (1 < 5^A.m) := ⟨one_lt_pow₀ (by decide) hn.ne'⟩
  exact hz'.ne_zero rfl

end
end CountingV3.Projected.Law
