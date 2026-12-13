import EvenPowerDigits.TwoAdic.Weighted
import EvenPowerDigits.Explicit.Buffers

namespace EvenPowerDigits.TwoAdic

noncomputable section

open Finset
open scoped Pointwise Classical

open Explicit

variable {t j : ℕ}

theorem lift_entry (t : ℕ) (v : Array ℕ) (u : ℕ) (hu : u < 2^t) :
    lift t v u = (entry v u : ℝ) := by
  rw [lift,map_natCast,ZMod.val_cast_of_lt hu]

theorem T_entry (t : ℕ) (v : Array ℕ) (u : ℕ) (hu : u < 2^(t+1)) :
    T (lift t v) u = (row v (2^t) (inverse (2^t)) u : ℝ) := by
  rw [(lift_represents _ _).apply_T _ (u:ℤ) (by simp),row_eq _ le_rfl,res_nat,
    Nat.mod_eq_of_lt hu]

def initial (t j : ℕ) := lift j (grow t j).1

def V (t h : ℕ) := lift t (Explicit.vector t h)

theorem initial_constant (t : ℕ) (u : ℤ_[2]) : initial t 0 u = 2^48 := by
  have he : (PadicInt.toZModPow 0 u).val = 0 := by
    have := ZMod.val_lt (PadicInt.toZModPow 0 u)
    simpa using this
  rw [initial,lift,he,initial_entry]
  norm_cast

theorem initial_step (hj : j < t) (u : ℕ) (hu : u < 2^(j+1)) :
    initial t (j+1) u = (⌊2*T (initial t j) u / 5⌋₊:ℝ) := by
  rw [initial,initial,lift_entry _ _ _ hu,grow_entry hj hu,T_entry _ _ _ hu,scale_floor]

theorem start (t : ℕ) : V t 0 = initial t t := by
  rw [V,vector_eq]
  rfl

theorem update_step (t h u : ℕ) (hu : u < 2^t) :
    V t (h+1) u = (⌊2 * max (T (V t h) u) (T (V t h) (u+2^t)) / 5⌋₊:ℝ) := by
  have hv : u+2^t < 2^(t+1) := by rw [pow_succ]; omega
  have hs : u < 2^(t+1) := by omega
  have hc : (u:ℤ_[2])+2^t = ((u+2^t:ℕ):ℤ_[2]) := by push_cast; rfl
  rw [V,V,lift_entry _ _ _ hu,vector_entry h hu,hc,T_entry _ _ _ hs,T_entry _ _ _ hv,
    scale_floor,Nat.cast_max]

theorem depends (t h : ℕ) (u v : ℤ_[2])
    (huv : PadicInt.toZModPow t u = PadicInt.toZModPow t v) :
    V t h u = V t h v := by simp only [V,lift,huv]

theorem Represents.constant_on {g : ℤ_[2] → ℝ} {a : ℤ → ℝ}
    (h : Represents j g a) (u v : ℤ_[2])
    (huv : PadicInt.toZModPow j u = PadicInt.toZModPow j v) : g u = g v :=
  (h u _ (rep_eq j u)).trans (h v _ (huv.symm.trans (rep_eq j u))).symm

theorem initial_succ (hj : j < t) (u : ℤ_[2]) :
    initial t (j+1) u = (⌊2*T (initial t j) u / 5⌋₊:ℝ) := by
  let i := (PadicInt.toZModPow (j+1) u).val
  have he : PadicInt.toZModPow (j+1) u = PadicInt.toZModPow (j+1) (i:ℤ_[2]) := by
    rw [map_natCast,ZMod.natCast_zmod_val]
  have h₁ := lift_represents (j+1) (grow t (j+1)).1
  have h₂ := (lift_represents j (grow t j).1).apply_T
  unfold initial
  rw [h₁.constant_on _ _ he,h₂.constant_on _ _ he]
  exact initial_step hj i (ZMod.val_lt _)

theorem T_periodic (t h : ℕ) (u : ℤ_[2]) :
    T (V t h) (u+2^t+2^t) = T (V t h) u := by
  refine (lift_represents _ _).apply_T.constant_on _ _ ?_
  rw [reduce_eq,add_assoc,add_sub_cancel_left,← two_mul,← pow_succ']

theorem V_succ (t h : ℕ) (u : ℤ_[2]) :
    V t (h+1) u = (⌊2 * max (T (V t h) u) (T (V t h) (u+2^t)) / 5⌋₊:ℝ) := by
  let i := (PadicInt.toZModPow (t+1) u).val
  have he : PadicInt.toZModPow (t+1) u = PadicInt.toZModPow (t+1) (i:ℤ_[2]) := by
    rw [map_natCast,ZMod.natCast_zmod_val]
  have he' : PadicInt.toZModPow (t+1) (u+2^t) =
      PadicInt.toZModPow (t+1) ((i:ℤ_[2])+2^t) := by rw [map_add,map_add,he]
  have hh : Represents t (V t h) _ := lift_represents t _
  have hh' : Represents t (V t (h+1)) _ := lift_represents t _
  rw [(hh'.weaken (Nat.le_succ t)).constant_on _ _ he,hh.apply_T.constant_on _ _ he,
    hh.apply_T.constant_on _ _ he']
  by_cases hi : i < 2^t
  · exact update_step _ _ _ hi
  have hu : i < 2^(t+1) := ZMod.val_lt _
  rw [pow_succ] at hu
  let k := i-2^t
  have hk : k < 2^t := by unfold k; omega
  have hi' : (i:ℤ_[2]) = (k:ℤ_[2])+2^t := by
    exact_mod_cast (show i = k+2^t by unfold k; omega)
  rw [hi',T_periodic,max_comm,depends t (h+1) _ (k:ℤ_[2]) (by
    rw [reduce_eq,add_sub_cancel_left])]
  exact update_step _ _ _ hk

/-- The two update rules stated without arrays, finite indices or any
assumption about the convergence of an iteration. -/
def startRule : ℕ → ℤ_[2] → ℝ
  | 0 => fun _ => 2^48
  | j+1 => fun u => (⌊2*T (startRule j) u / 5⌋₊:ℝ)

def improve (t : ℕ) (g : ℤ_[2] → ℝ) (u : ℤ_[2]) : ℝ :=
  ⌊2 * max (T g u) (T g (u+2^t)) / 5⌋₊

theorem startRule_eq (hj : j ≤ t) : startRule j = initial t j := by
  induction j with
  | zero => exact funext fun u => (initial_constant t u).symm
  | succ j ih =>
    ext u
    rw [startRule,ih (by omega),initial_succ hj]

theorem construction (t h : ℕ) : (improve t)^[h] (startRule t) = V t h := by
  induction h with
  | zero => rw [Function.iterate_zero_apply,start,startRule_eq le_rfl]
  | succ h ih =>
    rw [Function.iterate_succ_apply',ih]
    exact funext fun u => (V_succ t h u).symm

end
end EvenPowerDigits.TwoAdic
