module

public import CountingV3.Maximal

@[expose] public section


namespace CountingV3.Projected
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {i j k l s : ℕ}

theorem avg_eq (f : R5 (l+k) → ℝ) (a : R5 (l+k)) :
    avg l k f (down l k a) = P k f a := by
  let b := down l k a
  obtain ⟨u,hu⟩ : ∃ u : R5 k, a = join b u := by
    obtain ⟨u,he⟩ := (Units.mulLeft ((unit_nat k (by decide : ¬5 ∣ 2)).pow l).unit).surjective
      (↑(a.val/5^l))
    change (2:R5 k)^l*u = _ at he
    refine ⟨u,?_⟩
    rw [join_pack,he,pack,ZMod.val_cast_of_lt]
    · unfold b
      rw [down,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
    exact a.val_lt
  change avg l k f b = _
  conv_rhs => rw [hu,P_join]
  rw [avg,av]
  congr 1
  let e := Units.mulLeft ((unit_nat k (by decide : ¬5 ∣ 2)).pow l).unit
  simp_rw [join_pack]
  rw [show (∑ u : R5 k, f (pack b (2^l*u))) = ∑ u, f (pack b u) from
    Equiv.sum_comp e (fun u => f (pack b u))]
  symm
  refine sum_bij (fun u _ => pack b u) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    have hd := down_join b (e.symm u)
    rw [join_pack,show (2:R5 k)^l * e.symm u = u from e.apply_symm_apply _] at hd
    exact mem_filter.mpr ⟨mem_univ _,hd⟩
  · intro u _ v _ h
    have hh := congrArg ZMod.val h
    rw [pack_val,pack_val,add_right_inj,mul_right_inj' (by positivity)] at hh
    exact ZMod.val_injective _ hh
  intro z hz
  have he := (mem_filter.mp hz).2
  refine ⟨↑(z.val/5^l),mem_univ _,?_⟩
  rw [← he,pack,ZMod.val_cast_of_lt]
  · rw [down,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]
  rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]
  exact z.val_lt

theorem char_inc (hk : k ≤ s) (u : R5 k) (v : R5 s) :
    char5 (inc s u*v) = char5 ((u * (2:R5 k)^(s-k))*(v.val:R5 k)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [inc,Nat.add_sub_cancel,
    show (10:R5 (r+k))^r*(u.val:R5 (r+k))*v = ↑(10^r*u.val*v.val) by simp,
    show u*(2:R5 k)^r*(v.val:R5 k) = ↑(u.val*2^r*v.val) by simp,char_nat,char_nat]
  congr 1
  push_cast
  rw [pow_add (5:ℝ),show (10:ℝ)=2*5 by norm_num,mul_pow]
  field_simp

theorem project_ft (hk : k ≤ s) (f : R5 s → ℝ) (ξ : R5 s) :
    ft (P k f) ξ = if 5^k ∣ ξ.val then ft f ξ else 0 := by
  have he := ft_high (k := k) f ξ
  unfold high at he
  rw [ft_sub] at he
  let v : R5 k := -(2^(s-k)*(ξ.val:R5 k))
  have hh (u : R5 k) : char5 (-(inc s u*ξ)) = char5 (v*u) := by
    rw [← char_conj,char_inc hk,char_conj]
    congr 1
    unfold v
    ring
  have hv : v = 0 ↔ 5^k ∣ ξ.val := by
    rw [show v = _ from rfl,neg_eq_zero,← Nat.cast_ofNat (n := 2),((unit_nat k (by decide : ¬5 ∣ 2)).pow (s-k)).mul_right_eq_zero,
      ZMod.natCast_eq_zero_iff]
  simp_rw [hh,char_sum,hv] at he
  split_ifs at he ⊢
  · rw [div_self (pow_ne_zero _ (by norm_num)),sub_self,mul_zero,sub_eq_zero] at he
    exact he.symm
  rw [zero_div,sub_zero,mul_one,sub_eq_self] at he
  exact he

theorem project_parseval (hk : k ≤ j) (f : R5 (i+j) → ℝ) :
    av (fun a => (P k f a)^2) = av (fun a : R5 i =>
      ∑ ξ ∈ univ.filter (fun ξ : R5 j => 5^k ∣ ξ.val),
        ‖ft (fun u : R5 j => f (join a u)) ξ‖^2) := by
  rw [av_join (i := i) (j := j)]
  congr 1
  funext a
  rw [← energy]
  have he : (fun b : R5 j => P k f (join a b)) = P k (fun b => f (join a b)) := by
    unfold P
    simp only [inc_join hk]
  rw [he,sum_filter]
  refine sum_congr rfl fun ξ _ => ?_
  rw [project_ft hk]
  split <;> simp

end
end CountingV3.Projected
