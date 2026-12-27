import EvenPowerDigits.MomentTransfer

/-! The functions G and H in Section 3. This gives both the unrestricted
product formula and the transfer over a block of any length. -/

namespace EvenPowerDigits

open Finset

noncomputable def G (j z : ℕ) (t : ℝ) :=
  ∏ i ∈ range j, |phi (((z:ℝ) + t) / 10^(i+1))|

def numerators (j : ℕ) (a : ℤ) :=
  (range (10^j)).filter fun z : ℕ => (z:ℤ) ≡ a [ZMOD 5^j]

noncomputable def H (j : ℕ) (a : ℤ) (t : ℝ) :=
  ∑ z ∈ numerators j a, G j z t

theorem H_congr {j : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD 5^j]) (t : ℝ) :
    H j a t = H j b t := by
  have he : numerators j a = numerators j b := by
    ext z
    simp only [numerators,mem_filter]
    exact and_congr_right fun _ => ⟨(·.trans h), (·.trans h.symm)⟩
  rw [H,H,he]

@[simp] theorem G_zero (z : ℕ) (t : ℝ) : G 0 z t = 1 := by simp [G]

@[simp] theorem H_zero (a : ℤ) (t : ℝ) : H 0 a t = 1 := by simp [H,numerators,Int.ModEq]

theorem G_transform (j z : ℕ) (t : ℝ) :
    ‖∑ x ∈ words j, e ((x:ℝ) * (z+t) / 10^j)‖ = 5^j * G j z t := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    have hw : words 1 = range 5 := by ext d; simp [words,digit]; omega
    let u := ((z:ℝ)+t) / 10^(j+1)
    have hu (x d : ℕ) : e (((x+10*d:ℕ):ℝ) * (z+t) / 10^(j+1)) =
        e ((x:ℝ)*u) * e ((d:ℝ) * ((z:ℝ)+t) / 10^j) := by
      rw [← e_add]
      unfold u
      congr 1
      push_cast
      rw [pow_succ]
      field_simp
    rw [show words (j+1) = words (1+j) by rw [add_comm], words_split, hw, pow_one]
    simp_rw [hu, ← mul_sum, ← sum_mul]
    rw [norm_mul, digit_transform, ih, G, G, prod_range_succ, ← G, pow_succ]
    unfold u
    ring

theorem phi_period (t : ℝ) (z : ℕ) : |phi (t+z)| = |phi t| := by
  have he (d : ℕ) : e (d * (t + z)) = e (d * t) := by
    rw [mul_add,e_add,show (d:ℝ)*z = (((d:ℤ)*z:ℤ):ℝ) by push_cast; rfl,e_int,mul_one]
  have h := digit_transform (t+z)
  simp_rw [he] at h
  rw [digit_transform] at h
  linarith

theorem G_split (k j z u : ℕ) (t : ℝ) :
    G (k+j) (z+10^k*u) t = G k z t * G j u (((z:ℝ)+t)/10^k) := by
  unfold G
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    have he : (10:ℝ)^k = 10^(i+1)*10^(k-(i+1)) := by
      rw [← pow_add,Nat.add_sub_of_le hh]
    rw [show (((z+10^k*u:ℕ):ℝ)+t)/10^(i+1) =
        ((z:ℝ)+t)/10^(i+1) + ↑(10^(k-(i+1))*u:ℕ) by
        push_cast; rw [he]; field_simp; ring,phi_period]
  · apply prod_congr rfl
    intro i _
    rw [Nat.add_assoc, pow_add]
    congr 2
    push_cast
    field_simp
    ring

noncomputable def nextResidue (k j : ℕ) (a : ℤ) (z : ℕ) : ℤ :=
  ((5^j+1)/2)^k * ((a-z)/5^k)

theorem nextResidue_spec {k : ℕ} {a : ℤ} {z : ℕ} (h : (z:ℤ) ≡ a [ZMOD 5^k]) (j : ℕ) :
    10^k * nextResidue k j a z + z ≡ a [ZMOD 5^(k+j)] := by
  obtain ⟨d,hd⟩ := (by decide : Odd (5:ℤ)).pow (n := j)
  have he : (2:ℤ)*((5^j+1)/2) ≡ 1 [ZMOD 5^j] := by
    rw [show (2:ℤ)*((5^j+1)/2) = 1+5^j by omega]
    simp
  have hh := (he.pow k).mul_right ((a-z)/5^k)
  rw [one_pow,one_mul,mul_pow, mul_assoc] at hh
  have hc : (5:ℤ)^k * (2^k * nextResidue k j a z) ≡
      5^k*((a-z)/5^k) [ZMOD 5^k*5^j] := hh.mul_left'
  rw [Int.mul_ediv_cancel' h.dvd,← mul_assoc,← mul_pow, show (5:ℤ)*2=10 by decide,
    ← pow_add] at hc
  simpa using hc.add_right (z:ℤ)

theorem nextResidue_unique {k j : ℕ} {a b z : ℤ}
    (h : 10^k*a+z ≡ 10^k*b+z [ZMOD 5^(k+j)]) : a ≡ b [ZMOD 5^j] := by
  have hd := (Int.ModEq.add_right_cancel' z h).dvd
  rw [pow_add,← mul_sub,show (10:ℤ) = 5*2 by decide,mul_pow,mul_assoc,
    mul_dvd_mul_iff_left (by positivity)] at hd
  exact Int.modEq_iff_dvd.mpr
    (((Lift.prime5.coprime_iff_not_dvd.mpr (by decide : ¬(5:ℤ) ∣ 2)).pow_left).pow_right.dvd_of_dvd_mul_left hd)

theorem numerators_split (k j : ℕ) (a : ℤ) {z u : ℕ} (h : z < 10^k) :
    z + 10^k*u ∈ numerators (k+j) a ↔
      z ∈ numerators k a ∧ u ∈ numerators j (nextResidue k j a z) := by
  simp only [numerators,mem_filter,mem_range,h,true_and]
  have hl : z + 10^k*u < 10^(k+j) ↔ u < 10^j := by
    have hh : (z + 10^k*u)/10^k = u :=
      ((Nat.div_mod_unique (by positivity)).mpr ⟨rfl,h⟩).1
    rw [pow_add,mul_comm (10^k) (10^j), ← Nat.div_lt_iff_lt_mul (by positivity),hh]
  rw [hl,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, add_comm (z:ℤ)]
  constructor
  · rintro ⟨hu,he⟩
    have hz : (z:ℤ) ≡ a [ZMOD 5^k] := by
      have hh := he.of_dvd (pow_dvd_pow _ (Nat.le_add_right k j))
      have hd : (5:ℤ)^k ∣ 10^k * u := dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd (by decide : (5:ℤ) ∣ 10) k) _
      exact (by simpa using ((Int.modEq_zero_iff_dvd.mpr hd).add_right (z:ℤ)).symm.trans hh)
    exact ⟨hz,hu,nextResidue_unique (he.trans (nextResidue_spec hz j).symm)⟩
  · rintro ⟨hz,hu,he⟩
    refine ⟨hu,Int.ModEq.trans ?_ (nextResidue_spec hz j)⟩
    have hh := (he.mul_left (2^k)).mul_left' (c := (5:ℤ)^k)
    rw [← mul_assoc,← mul_assoc,← mul_pow,show (5:ℤ)*2=10 by decide,← pow_add] at hh
    exact hh.add_right _

/-- Block transfer. Each lower numerator selects a fixed translate and
an affine permutation of the residue variable at the next level. -/
theorem H_split (k j : ℕ) (a : ℤ) (t : ℝ) :
    H (k+j) a t = ∑ z ∈ numerators k a,
      G k z t * H j (nextResidue k j a z) (((z:ℝ)+t)/10^k) := by
  unfold H
  simp_rw [mul_sum]
  rw [sum_sigma']
  symm
  have he (z u : ℕ) (hz : z ∈ numerators k a) :
      (z+10^k*u)/10^k = u ∧ (z+10^k*u)%10^k = z :=
    (Nat.div_mod_unique (by positivity)).mpr ⟨rfl,mem_range.mp (mem_filter.mp hz).1⟩
  refine sum_bij' (fun p _ => p.1 + 10^k*p.2) (fun X _ => ⟨X%10^k,X/10^k⟩)
    ?_ ?_ ?_ (fun X _ => Nat.mod_add_div X _) (fun _ _ => (G_split _ _ _ _ _).symm)
  · rintro ⟨z,u⟩ hp
    obtain ⟨hz,hu⟩ := mem_sigma.mp hp
    exact (numerators_split k j a (mem_range.mp (mem_filter.mp hz).1)).mpr ⟨hz,hu⟩
  · intro X hX
    apply mem_sigma.mpr
    apply (numerators_split k j a (Nat.mod_lt X (by positivity))).mp
    rwa [Nat.mod_add_div]
  · rintro ⟨z,u⟩ hp
    obtain ⟨hu,hz⟩ := he z u (mem_sigma.mp hp).1
    dsimp
    rw [hu,hz]

end EvenPowerDigits
