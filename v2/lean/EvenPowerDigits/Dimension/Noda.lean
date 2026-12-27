import EvenPowerDigits.Dimension.Decimal
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! Noda's inequality for indicator functions. The extended-real logarithm
keeps the convention log 0 = -∞ even for a nonempty alphabet. -/

namespace EvenPowerDigits.Noda

noncomputable section

open Finset Filter Real Dim
open scoped Topology Classical

def Ω (n : ℕ) := (range (10^n)).filter fun w => ∃ k ≥ n, 2^k % 10^n = w

theorem mem_Ω {n w : ℕ} (hn : 0 < n) :
    w ∈ Ω n ↔ w < 10^n ∧ 2^n ∣ w ∧ ¬ 5 ∣ w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Ω,mem_filter,mem_range]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ending_factors _ _ hi
  intro h
  obtain ⟨i,hi,_⟩ := (ending_iff k w hw).mpr h
  exact ⟨_,Nat.le_add_right _ _,hi⟩

theorem Ω_card (s : ℕ) : (Ω (s+1)).card = 4*5^s := by
  let f := fun i : Fin (4*5^s) => 2^(s+1+i.val) % 10^(s+1)
  have he : Ω (s+1) = univ.image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨hh,h⟩ := (mem_Ω (Nat.succ_pos s)).mp hw
      obtain ⟨i,hi,_⟩ := (ending_iff s w hh).mpr h
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
    intro hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (mem_Ω (Nat.succ_pos s)).mpr
      ⟨Nat.mod_lt _ (by positivity),ending_factors _ _ (Nat.le_add_right _ _)⟩
  have hi : Function.Injective f := by
    intro i j h
    have hh := (endings s _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)).mp h
    exact Fin.ext ((hh.add_left_cancel' (s+1)).eq_of_lt_of_lt i.isLt j.isLt)
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem Ω_size {n : ℕ} (hn : 0 < n) : ((Ω n).card:ℝ) = 4/5 * (5:ℝ)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Ω_card,pow_succ]
  push_cast
  ring

def numerator (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ w ∈ Ω n, ∏ i ∈ range n, if digit w i ∈ D then (1:ℝ) else 0

def Ψ (D : Finset ℕ) (n : ℕ) : EReal :=
  ((1/(n:ℝ):ℝ):EReal) * ENNReal.log (ENNReal.ofReal (numerator D n / (Ω n).card))

theorem numerator_eq (D : Finset ℕ) (n : ℕ) :
    numerator D n = ((Ω n ∩ language 10 D n).card : ℝ) := by
  have h : Ω n ∩ language 10 D n = (Ω n).filter fun w => ∀ i ∈ range n, digit w i ∈ D := by
    apply Finset.ext
    intro w
    rw [mem_inter,language,mem_filter,mem_filter]
    exact ⟨fun ⟨hw,_,h⟩ => ⟨hw,h⟩,fun ⟨hw,h⟩ => ⟨hw,(mem_filter.mp hw).1,h⟩⟩
  rw [h,Dim.indicator_sum,numerator]
  simp only [prod_boole]

theorem numerator_le {D : Finset ℕ} (hD : D ⊆ range 10) (hm : 2 ≤ D.card)
    {n : ℕ} (hn : 0 < n) : numerator D n ≤ (decimal D hD hm).M n := by
  rw [numerator_eq]
  refine le_trans ?_ ((decimal D hD hm).F_le n 0)
  rw [System.F,Nat.cast_le]
  apply card_le_card
  intro w hw
  obtain ⟨hw,hl⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨hl,(ZMod.natCast_eq_zero_iff _ _).mpr ((mem_Ω hn).mp hw).2.1⟩

theorem repeated_digit {d w n : ℕ} (h : w ∈ language 10 {d} n) :
    9*w + d = 10^n*d := by
  induction n generalizing w with
  | zero =>
    have hh := (mem_language.mp h).1
    simp at hh
    simp [hh]
  | succ n ih =>
    rw [Nat.add_comm n 1,language_split (by decide : 0 < 10)] at h
    obtain ⟨hl,hh⟩ := h
    have he := (mem_language.mp hl).2 0 (by decide)
    simp only [pow_one] at hl hh
    have hd : w % 10 = d := by simpa [Nat.mod_mod] using he
    have ht := ih hh
    rw [pow_succ',mul_assoc]
    omega

theorem small_empty {D : Finset ℕ} (hD : D ⊆ range 10) (hm : D.card ≤ 1) {n : ℕ}
    (hn : 4 ≤ n) : numerator D n = 0 := by
  rw [numerator_eq]
  suffices Ω n ∩ language 10 D n = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hw,hl⟩ := mem_inter.mp hw
  obtain ⟨_,h₂,h₅⟩ := (mem_Ω (by omega : 0 < n)).mp hw
  have he := (mem_language.mp hl).2 0 (by omega)
  let d := w / 10^0 % 10
  have hd : d < 10 := mem_range.mp (hD he)
  have hc : D = {d} := eq_of_subset_of_card_le (singleton_subset_iff.mpr he) (by simpa using hm) |>.symm
  rw [hc] at hl
  have hh := repeated_digit hl
  have h : 2^n ∣ d := by
    rw [Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h₂ 9),hh]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) _) _
  have hz : d = 0 := Nat.eq_zero_of_dvd_of_lt ((pow_dvd_pow 2 hn).trans h) (by omega)
  rw [hz] at hh
  exact h₅ (by simp [show w = 0 by simpa using hh])

theorem Ψ_zero {D : Finset ℕ} {n : ℕ} (hn : 0 < n) (h : numerator D n = 0) : Ψ D n = ⊥ := by
  rw [Ψ,h,zero_div,ENNReal.ofReal_zero,ENNReal.log_zero,EReal.coe_mul_bot_of_pos (by positivity)]

theorem upper_Ψ {D : Finset ℕ} (hD : D ⊆ range 10) (hm : 2 ≤ D.card)
    {n : ℕ} (hn : 0 < n) :
    Ψ D n ≤ ↑(log ((decimal D hD hm).M n)/n - log (4/5)/n - log 5) := by
  have hh : 0 ≤ numerator D n := by rw [numerator_eq]; positivity
  rcases hh.eq_or_lt with h|h
  · rw [Ψ_zero hn h.symm]
    exact bot_le
  have hc : 0 < ((Ω n).card:ℝ) := by rw [Ω_size hn]; positivity
  rw [Ψ, ENNReal.log_ofReal_of_pos (div_pos h hc),← EReal.coe_mul,EReal.coe_le_coe_iff,
    log_div h.ne' hc.ne',Ω_size hn,log_mul (by norm_num) (by positivity), log_pow]
  have hl := log_le_log h (numerator_le hD hm hn)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith

/-- Corollary 5.2. The functions in the product are exactly the indicator
functions of the digit set, including leading zero positions. -/
theorem indicator_limsup (D : Finset ℕ) (hD : D ⊆ range 10) :
    limsup (Ψ D) atTop ≤ ENNReal.log (ENNReal.ofReal ((D.card:ℝ)/10)) := by
  rcases lt_or_ge D.card 2 with hm|hm
  · refine limsup_le_of_le ?_ ?_
    · isBoundedDefault
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Ψ_zero (by omega) (small_empty hD (by omega) hn)]
    exact bot_le
  have hp : (0:ℝ) < D.card := by exact_mod_cast (show 0 < D.card by omega)
  rw [ENNReal.log_ofReal_of_pos (by positivity)]
  let S := decimal D hD hm
  have hz : Tendsto (fun n : ℕ => log (4/5)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := EReal.tendsto_coe.mpr ((S.M_sub.tends.sub hz).sub_const (log 5))
  refine (limsup_le_limsup (v := fun n : ℕ =>
    ((log (S.M n)/n - log (4/5)/n - log 5:ℝ):EReal)) ?_).trans_eq (ht.limsup_eq.trans ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact upper_Ψ hD hm hn
  have he : S.M_sub.rate = log D.card - log 2 := decimal_rate _ _ _
  rw [he,sub_zero,log_div hp.ne' (by norm_num),show (10:ℝ) = 2*5 by norm_num,
    log_mul (by norm_num) (by norm_num), sub_sub]

/-- The nonzero singleton word in the proof of Corollary 5.2. -/
theorem singleton_valuation {d w n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hw : w ∈ language 10 {d} n) :
    w = d*(10^n-1)/9 ∧ padicValNat 2 w = padicValNat 2 d := by
  have he := repeated_digit hw
  have ht : 1 < 10^n := one_lt_pow₀ (by decide) hn.ne'
  have hh : 9*w = d*(10^n-1) := by
    rw [mul_comm d, Nat.sub_mul,one_mul]
    omega
  have hw' : 0 < w := Nat.pos_of_mul_pos_left
    (hh.symm ▸ (Nat.mul_pos hd (by omega)) : 0 < 9*w)
  have ho : ¬ 2 ∣ 10^n-1 := by
    have := dvd_pow (by decide : 2 ∣ 10) hn.ne'
    omega
  refine ⟨by rw [← hh,Nat.mul_div_cancel_left _ (by decide)],?_⟩
  have hv := congrArg (padicValNat 2) hh
  rw [padicValNat.mul (by decide) hw'.ne',padicValNat.mul hd.ne' (by omega),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9),padicValNat.eq_zero_of_not_dvd ho,
    zero_add,add_zero] at hv
  exact hv

end
end EvenPowerDigits.Noda
