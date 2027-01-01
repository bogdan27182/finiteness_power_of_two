module

public import CountingV3.Parseval

@[expose] public section


/-! From exceptional residue classes for each mask to exceptional integer steps
for the full decimal expansion, for any fixed bound on the number of odd digits. -/
namespace CountingV3
noncomputable section
open Real Finset Filter EvenPowerDigits.Statements
open scoped Classical

def progression (K : ℕ) (X : ℝ) (a m : ℕ) (b : ℤ) :=
  (Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
    1 ≤ b + (a:ℤ)*j ∧ oddCount (m*2^(b+(a:ℤ)*j).toNat) ≤ K

def DensityBound (e : ℝ) : Prop :=
  ∀ K : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ ε*X ∧
      ∀ a ∈ Icc 1 ⌊X⌋₊, ¬ 5 ∣ a → a ∉ bad → ∀ m : ℕ, ¬ 5 ∣ m → ∀ b : ℤ,
        ((progression K X a m b).card:ℝ) ≤ A * X ^ e

private theorem union_bound {α β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    {B : ℝ} (h : ∀ i ∈ S, ((f i).card:ℝ) ≤ B) :
    ((S.biUnion f).card:ℝ) ≤ S.card * B := by
  calc
    _ ≤ ∑ i ∈ S, ((f i).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ S, B := sum_le_sum h
    _ = _ := by simp

theorem prog_le {s a m K : ℕ} {b : ℤ} {X B : ℝ}
    (h : ∀ i ∈ families s K, ((hits s X a m b i).card:ℝ) ≤ B) :
    ((progression K X a m b).card:ℝ) ≤ (families s K).card * B := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (union_bound _ _ h)
  intro j hj
  obtain ⟨hj,hp,hk⟩ := mem_filter.mp hj
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    (mask_card s _).trans hk⟩,mem_filter.mpr ⟨hj,hp,rfl⟩⟩

private def reps {s : ℕ} (X : ℝ) (u : Units5 s) :=
  (Icc 1 ⌊X⌋₊).filter fun i : ℕ => (i : ZMod (5^s)) = u.val

private theorem reps_card {s : ℕ} {X : ℝ} (hX : (5:ℝ)^s ≤ X) (u : Units5 s) :
    ((reps X u).card:ℝ) ≤ 2*X/5^s := by
  have hh : (reps X u).card ≤ (range (⌊X⌋₊ / 5^s + 1)).card := by
    apply card_le_card_of_injOn (fun a : ℕ => a / 5^s)
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp ha).1).2))
    intro a ha b hb he
    have hm : a ≡ b [MOD 5^s] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    change a / 5^s = b / 5^s at he
    exact (Nat.mod_add_div a (5^s)).symm.trans (by rw [show a % 5^s = b % 5^s from hm,he,Nat.mod_add_div])
  rw [card_range] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine (add_le_add_left Nat.cast_div_le 1).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,div_add_one (by positivity),div_le_div_iff_of_pos_right (by positivity)]
  linarith only [hX,Nat.floor_le (le_trans (by positivity) hX)]

private theorem length_small {p X : ℝ} (hp : 3 ≤ p) (hX : 1 ≤ X) :
    (5:ℝ) ^ t p X ≤ X := by
  apply (log_le_log_iff (by positivity) (by linarith)).mp
  rw [log_pow]
  have h₀ : p * (L p X:ℝ) ≤ (L p X:ℝ)*(2*p-1) := by
    rw [mul_comm p]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh := length_le hp hX
  rw [← mul_assoc] at hh
  exact (mul_le_mul_of_nonneg_right ((block_le hp X).trans h₀)
    (log_pos (by norm_num)).le).trans hh

private theorem losses {p η : ℝ} (hp : 3 ≤ p) (hu : p ≤ 4) (hη : 0 ≤ η) (hη' : η < 1)
    (K : ℕ) (D : ℝ) (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ((families (2*t p X) K).card:ℝ) * D * η ^ L p X * 2 ≤ ε := by
  have hl : Tendsto (L p) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 5)).atTop_div_const
      (show 0 < 2*p-1 by linarith))
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one K hη hη').comp hl).const_mul (2*D*9^K)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),hl.eventually (eventually_ge_atTop 1)] with X hx hL
  have hn : (1:ℝ) ≤ L p X := by exact_mod_cast hL
  have ht : ((2*t p X : ℕ):ℝ)+1 ≤ 9 * (L p X:ℝ) := by
    push_cast
    nlinarith only [hn,hu,block_le hp X]
  have hc : ((families (2*t p X) K).card:ℝ) ≤ (9*(L p X:ℝ))^K :=
    le_trans (by exact_mod_cast family_bound (2*t p X) K) (pow_le_pow_left₀ (by positivity) ht _)
  change 2*D*9^K*((L p X:ℝ)^K * η ^ L p X) < ε at hx
  calc
    _ ≤ (9*(L p X:ℝ))^K * D * η ^ L p X * 2 := by gcongr
    _ = 2*D*9^K*((L p X:ℝ)^K * η ^ L p X) := by rw [mul_pow]; ring
    _ ≤ ε := hx.le

theorem density {p e e' η : ℝ} (hp : 3 ≤ p) (hu : p ≤ 4) (hη : 0 ≤ η) (hη' : η < 1)
    (he : e < e') (h : MostSteps p e η) : DensityBound e' := by
  obtain ⟨A,D,hA,hD,h⟩ := h
  intro K
  refine ⟨2^K*A,by positivity,?_⟩
  intro ε heps
  filter_upwards [h,eventually_ge_atTop (1:ℝ),log_loss hp (sub_pos.mpr he) K,
    losses hp hu hη hη' K D hD heps] with X hx hX hl hd
  have hpos : 0 < X := by linarith
  let s := t p X
  let F := families (2*s) K
  choose! bad hc hg using hx
  let U := F.biUnion bad
  refine ⟨U.biUnion (reps X),?_,?_⟩
  · have hh : (U.card:ℝ) ≤ F.card * (D * Fintype.card (Units5 s) * η^L p X) :=
      union_bound F bad fun i hi => hc i (mem_powerset.mp (mem_filter.mp hi).1)
    have hq : (Fintype.card (Units5 s):ℝ) ≤ (5:ℝ)^s := by
      rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le _
    calc
      _ ≤ U.card * (2*X/5^s) := union_bound _ _ fun u _ => reps_card (length_small hp hX) u
      _ ≤ (F.card * (D * (5:ℝ)^s * η^L p X)) * (2*X/5^s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hh.trans (by gcongr)
      _ = (F.card * D * η ^ L p X * 2) * X := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hd hpos.le
  intro a ha ha₅ ha' m hm b
  let u := ZMod.unitOfCoprime a
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr ha₅).symm.pow_right s)
  have hh (T : Finset ℕ) (ht : T ∈ F) : u ∉ bad T :=
    fun hu => ha' (mem_biUnion.mpr ⟨u,mem_biUnion.mpr ⟨T,ht,hu⟩,mem_filter.mpr ⟨ha,rfl⟩⟩)
  have hb : (F.card:ℝ) ≤ 2^K * X ^ (e'-e) :=
    le_trans (by exact_mod_cast family_bound (2*s) K) hl
  have hm' : ∀ T ∈ F, ((hits (2*s) X a m b T).card : ℝ) ≤ A*X^e :=
    fun T ht => hg T (mem_powerset.mp (mem_filter.mp ht).1) u (hh T ht) a m b
      (mem_Icc.mp ha).1 ha₅ hm rfl
  refine (prog_le hm').trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  rw [rpow_sub hpos]
  exact le_of_eq (by field_simp)

end
end CountingV3
