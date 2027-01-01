module

public import CountingV3.ShapeReduce

@[expose] public section


namespace CountingV3.Projected.Shape
noncomputable section
open CountingV3.Slope
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

variable {n r h i : ℕ} (S : Shape n)

def value (r h : ℕ) (c : ℤ) (F : R5 h → ℝ) (x y : ℝ) (u : R5 r) (b : R5 h) :=
  ∑ v ∈ fiber r c, phi r x (lo r (S.f v u.val)) *
    (F (lo h (S.m v b.val)) * phi h y (lo h (S.g v b.val u.val)))

theorem value_nn {F : R5 h → ℝ} (hf : ∀ z, 0 ≤ F z) (c : ℤ) (x y : ℝ)
    (u : R5 r) (b : R5 h) :
    0 ≤ S.value r h c F x y u b :=
  sum_nonneg fun _ _ => mul_nonneg (pos ..) (mul_nonneg (hf _) (pos ..))

theorem input (hr : r ≤ n) (hh : h ≤ r) (z : ℕ) :
    cut (hh.trans hr) (↑(z:R5 r).val:R5 n) = ↑z := by
  rw [map_natCast,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hh)

theorem value_nat (hr : r ≤ n) (hh : h ≤ r) (c : ℤ) (F : R5 h → ℝ)
    (x y : ℝ) (u b : ℕ) :
    S.value r h c F x y u b =
      ∑ v ∈ fiber r c, phi r x (lo r (S.f v u)) *
        (F (lo h (S.m v b)) * phi h y (lo h (S.g v b u))) := by
  have hn := hh.trans hr
  refine sum_congr rfl fun v _ => ?_
  simp only [f,g,m,invPart,lo_cut hr,lo_cut hn,map_add,map_mul,map_sub,
    input hr hh u,input hr le_rfl u,input hn le_rfl b,map_natCast (cut hr) u,
    map_natCast (cut hn) u,map_natCast (cut hn) b]

theorem split_value (hr : i+r ≤ n) (hh : h ≤ r)
    (c : ℤ) (F : R5 (i+h) → ℝ) (x y : ℝ) (a b : R5 i) (u : R5 r) (q : R5 h) :
    S.value (i+r) (i+h) c F x y (join a u) (join b q) =
      ∑ v ∈ fiber (i+r) c, phi (i+r) x (lo (i+r) (S.f v (a.val+10^i*(u.val:R5 n)))) *
        (F (lo (i+h) (S.m v (b.val+10^i*(q.val:R5 n)))) *
          phi (i+h) y (lo (i+h) (S.g v (b.val+10^i*(q.val:R5 n))
          (a.val+10^i*(u.val:R5 n))))) := by
  rw [Slope.join,Slope.join,S.value_nat hr (Nat.add_le_add_left hh _)]
  push_cast
  rfl

theorem init_perm (hn : 0 < n) (hv : S.valid) (hr : r ≤ n) (v : ℕ) :
    ∃ e : Equiv.Perm (R5 r), ∀ u, lo r (S.f v u.val) = e u := by
  have hu := (change_unit hn hv.2.1 hv.2.2.1 (v:R5 n)).map (cut hr)
  refine ⟨(Units.mulRight hu.unit).trans (Equiv.addLeft (cut hr (S.a*v))),fun u => ?_⟩
  rw [f,lo_cut hr,map_add,map_mul (cut hr) (↑u.val:R5 n),map_natCast,ZMod.natCast_zmod_val]
  rfl

end
end CountingV3.Projected.Shape
