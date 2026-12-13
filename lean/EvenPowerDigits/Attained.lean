import EvenPowerDigits.Search.CRT
import EvenPowerDigits.Explicit.Rows

/-! The exact complete-period identity of Section 2, including both units
digits. The same set of words provides an independent specification of
the initial levels in Section 8. -/

namespace EvenPowerDigits

open Finset Lift Search

variable {N j e m W : ℕ}

def admissibleEnd (j W : ℕ) := W ∈ words j ∧ 2^j ∣ W ∧ ¬ 5 ∣ W

def attained (j : ℕ) (τ : ℤ) := (fiber j (-τ)).filter fun W : ℕ => ¬ (5:ℤ) ∣ W+τ

theorem mem_attained {τ : ℤ} :
    W ∈ attained j τ ↔ W ∈ words j ∧ (2:ℤ)^j ∣ (W:ℤ)+τ ∧ ¬ (5:ℤ) ∣ W+τ := by
  simp only [attained,fiber,mem_filter,sub_neg_eq_add,and_assoc]

theorem attained_zero : W ∈ attained j 0 ↔ admissibleEnd j W := by
  rw [mem_attained,admissibleEnd,add_zero]
  norm_cast

theorem ending_criterion (j : ℕ) (τ : ℤ) (W : ℕ) :
    W ∈ attained (j+1) τ ↔ W ∈ words (j+1) ∧
      ∃ m ∈ window j, (2:ℤ)^m - τ ≡ W [ZMOD 10^(j+1)] := by
  rw [mem_attained]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h₂,h₅⟩
    obtain ⟨m,hm,he⟩ := realize_congr j h₂ h₅
    exact ⟨m,hm,by simpa using he.sub_right τ⟩
  rintro ⟨m,hm,he⟩
  have hm' : j+1 ≤ m := (show j+1 ≤ 5^j from Nat.lt_pow_self (by decide)).trans
    (mem_Ico.mp hm).1
  have hc : (2:ℤ)^m ≡ W+τ [ZMOD 10^(j+1)] := by simpa using he.add_right τ
  have h2 := hc.of_dvd (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 10) _)
  have h5 := hc.of_dvd ((by decide : (5:ℤ) ∣ 10).trans (dvd_pow_self _ (Nat.succ_ne_zero _)))
  exact ⟨h2.dvd_iff.mp (pow_dvd_pow _ hm'),mt h5.dvd_iff.mpr (unit_two m)⟩

theorem window_unique {a b : ℕ} (ha : a ∈ window j) (hb : b ∈ window j)
    (he : (2:ℤ)^a ≡ 2^b [ZMOD 10^(j+1)]) : a = b := by
  obtain ⟨ha₀,ha₁⟩ := mem_Ico.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Ico.mp hb
  have h : 2^a % 10^(j+1) = 2^b % 10^(j+1) := by
    apply Int.natCast_modEq_iff.mp
    simpa using he
  have hlen : j+1 ≤ 5^j := Nat.lt_pow_self (by decide)
  have hp := (endings j a b (hlen.trans ha₀) (hlen.trans hb₀)).mp h
  have hr : a - 5^j ≡ b - 5^j [MOD 4*5^j] := by
    apply Nat.ModEq.add_left_cancel' (5^j)
    rwa [Nat.add_sub_of_le ha₀,Nat.add_sub_of_le hb₀]
  rw [pow_succ] at ha₁ hb₁
  have := hr.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem tested_eq_attained (j : ℕ) (τ : ℤ) :
    (tested j (range (j+1)) τ).card = (attained (j+1) τ).card := by
  classical
  refine card_bij (fun m _ => ending (j+1) ((2:ℤ)^m-τ)) ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    exact (ending_criterion j τ _).mpr ⟨ending_mem_words hp,m,hm,(ending_congr _ _).symm⟩
  · intro a ha b hb he
    apply window_unique (mem_filter.mp ha).1 (mem_filter.mp hb).1
    have hc : (2:ℤ)^a-τ ≡ 2^b-τ [ZMOD 10^(j+1)] := by
      exact (ending_congr _ _).symm.trans (he ▸ ending_congr _ _)
    simpa using hc.add_right τ
  intro W hW
  obtain ⟨hw,m,hm,hc⟩ := (ending_criterion j τ W).mp hW
  have hp : passes (range (j+1)) ((2:ℤ)^m-τ) := by
    intro i hi
    rw [digit_congr (mem_range.mp hi) hc]
    exact (passes_nat _ _).mpr (mem_filter.mp hw).2 i hi
  refine ⟨m,mem_filter.mpr ⟨hm,hp⟩,?_⟩
  have hl : W < 10^(j+1) := mem_range.mp (mem_filter.mp hw).1
  rw [ending,show ((2:ℤ)^m-τ) % 10^(j+1) = W % (10:ℤ)^(j+1) from hc,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hl),Int.toNat_natCast]

theorem R_iff (hj : 0 < j) (hW : W < 10^j) :
    (∃! e : ℕ, e < period j ∧ R j e = W) ↔ 2^j ∣ W ∧ ¬ 5 ∣ W := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  constructor
  · rintro ⟨e,⟨_,rfl⟩,_⟩
    refine ⟨R_dvd _ _,?_⟩
    intro hd
    have hh := ((R_five hj e).dvd_iff (dvd_pow_self _ (Nat.succ_ne_zero _))).mp hd
    exact unit_two e (by exact_mod_cast hh)
  intro h
  obtain ⟨i,hi,_⟩ := (ending_iff j W hW).mpr h
  let m := j+1+i.val
  have hm : j+1 ≤ m := Nat.le_add_right _ _
  let a := m % period (j+1)
  have ha := Nat.mod_lt m (P_pos (j+1))
  have he : R (j+1) a = W :=
    (R_of_congr hj hm (Nat.mod_modEq _ _).symm).symm.trans hi
  refine ⟨a,⟨ha,he⟩,fun b hb => ?_⟩
  have hc := (endings j (b+period (j+1)) (a+period (j+1))
    ((P_ge _).trans (Nat.le_add_left _ _)) ((P_ge _).trans (Nat.le_add_left _ _))).mp
      (hb.2.trans he.symm)
  exact (Nat.ModEq.add_right_cancel' _ hc).eq_of_lt_of_lt hb.1 ha

theorem node_end (hj : 0 < j) (he : Node N j e) : admissibleEnd j (R j e) := by
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (R_lt j e),fun i hi =>
    he.good i (mem_range.mp hi)⟩,R_dvd j e,?_⟩
  intro hd
  have hh := ((R_five hj e).dvd_iff (dvd_pow_self _ hj.ne')).mp hd
  exact unit_two e (by exact_mod_cast hh)

theorem nodes_eq_attained (hj : 0 < j) (hN : period j ≤ N+1) :
    (nodes N j).card = (attained j 0).card := by
  refine card_bij (fun e _ => R j e) ?_ ?_ ?_
  · intro e he
    exact attained_zero.mpr (node_end hj (mem_nodes.mp he))
  · intro e he e' he' hh
    have hu := node_end hj (mem_nodes.mp he)
    have h := (R_iff hj (R_lt j e)).mpr hu.2
    exact h.unique ⟨(mem_nodes.mp he).range,rfl⟩ ⟨(mem_nodes.mp he').range,hh.symm⟩
  intro W hW
  obtain ⟨hw,h'⟩ := attained_zero.mp hW
  obtain ⟨e,⟨he,h⟩,_⟩ := (R_iff hj (mem_range.mp (mem_filter.mp hw).1)).mpr h'
  refine ⟨e,mem_nodes.mpr ⟨he,by omega,?_⟩,h⟩
  rw [h]
  exact fun i hi => (mem_filter.mp hw).2 i (mem_range.mpr hi)

/-- Integer representative of -a/5 modulo 2^j. -/
def negFifth (j a : ℕ) : ℤ := -(a : ℤ)*Explicit.inverse (2^j)

theorem negFifth_spec (j a : ℕ) : 5 * negFifth j a ≡ -(a:ℤ) [ZMOD 2^j] := by
  unfold negFifth
  rw [mul_left_comm]
  simpa using (Explicit.inv_spec j).mul_left (-(a:ℤ))

theorem remove_units (j a X : ℕ) :
    2^(j+1) ∣ 10*X+2*a ↔ (2:ℤ)^j ∣ (X:ℤ) - negFifth j a := by
  have h : (2:ℤ)^(j+1) ∣ 10 * negFifth j a + 2 * a - 0 := by
    have hd := (negFifth_spec j a).symm.dvd
    rw [pow_succ']
    rw [show 10 * negFifth j a + 2 * a - 0 = 2 * (5 * negFifth j a - -(a:ℤ)) by ring]
    exact mul_dvd_mul (dvd_refl (2:ℤ)) hd
  have ht := strip j X _ _ _ h
  simp only [hit,sub_zero] at ht
  have he : (2:ℤ)^(j+1) ∣ 10 * X + 2 * a ↔ (2:ℤ)^j ∣ (X:ℤ) - negFifth j a := by
    split_ifs at ht <;> first | contradiction | tauto
  exact_mod_cast he

theorem units_card (j a : ℕ) (ha : a = 1 ∨ a = 2) :
    ((attained (j+1) 0).filter fun W => W%10 = 2*a).card =
      (fiber j (negFifth j a)).card := by
  symm
  refine card_bij (fun X _ => 10*X+2*a) ?_ (fun _ _ _ _ he => by omega) ?_
  · intro X hX
    obtain ⟨hw,hd⟩ := mem_filter.mp hX
    rw [mem_filter,attained_zero,admissibleEnd,mem_words_succ,remove_units]
    exact ⟨⟨⟨by omega,by rwa [show (10*X+2*a)/10=X by omega]⟩,hd,by omega⟩,by omega⟩
  intro W hW
  rw [mem_filter,attained_zero,admissibleEnd,mem_words_succ] at hW
  obtain ⟨⟨⟨_,hw⟩,hd,_⟩,h⟩ := hW
  have he : 10*(W/10)+2*a=W := by omega
  exact ⟨W/10,mem_filter.mpr ⟨hw,(remove_units _ _ _).mp (by rwa [he])⟩,he⟩

/-- The two summands in (4) are f_j(-1/5) and f_j(-2/5). -/
theorem actual_end (j : ℕ) :
    ((tested j (range (j+1)) 0).card : ℤ) =
      f j (negFifth j 1) + f j (negFifth j 2) := by
  let A := attained (j+1) 0
  have hu : A = A.filter (fun W => W%10 = 2*1) ∪ A.filter (fun W => W%10 = 2*2) := by
    ext W
    rw [mem_union,mem_filter,mem_filter]
    constructor
    · intro h
      obtain ⟨hw,h2,h5⟩ := attained_zero.mp h
      have ha := ((mem_words_succ _ _).mp hw).1
      have hd := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans h2
      rcases (by omega : W%10 = 2*1 ∨ W%10 = 2*2) with h'|h'
      · exact .inl ⟨h,h'⟩
      exact .inr ⟨h,h'⟩
    exact fun h => h.elim And.left And.left
  have hd : Disjoint (A.filter (fun W => W%10 = 2*1)) (A.filter (fun W => W%10 = 2*2)) := by
    apply disjoint_left.mpr
    intro W h₁ h₂
    exact absurd ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2) (by decide)
  unfold A at hu hd
  rw [tested_eq_attained,hu,card_union_of_disjoint hd,units_card _ _ (.inl rfl),
    units_card _ _ (.inr rfl),f_eq_card,f_eq_card,Nat.cast_add]

end EvenPowerDigits
