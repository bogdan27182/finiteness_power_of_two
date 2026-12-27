module

public import EvenPowerDigits.Dimension.Projection

@[expose] public section


/-! Digit trees. A node is a residue class meeting the set. We use a
representative in the leaf set when referring to a particular node. -/

namespace EvenPowerDigits.Dim

open Finset
open scoped Pointwise

variable {P m t u s : ℕ} {X Y : Finset (Level P m)}

def slice (X : Finset (Level P m)) (t : ℕ) (a : Level P m) :=
  X.filter fun x => proj t x = proj t a

def lifts (X : Finset (Level P m)) (t u : ℕ) (a : Level P m) :=
  (slice X t a).image (proj u)

def Splits (X : Finset (Level P m)) (t : ℕ) : Prop :=
  ∀ a ∈ X, ∃ b ∈ X, proj t b = proj t a ∧ proj (t+1) b ≠ proj (t+1) a

def Filled (X : Finset (Level P m)) (t u R : ℕ) : Prop :=
  ∀ a ∈ X, R ≤ (lifts X t u a).card

@[simp] theorem mem_slice {x a : Level P m} :
    x ∈ slice X t a ↔ x ∈ X ∧ proj t x = proj t a := mem_filter

theorem mem_lifts {x : Level P u} {a : Level P m} :
    x ∈ lifts X t u a ↔ ∃ z ∈ X, proj t z = proj t a ∧ proj u z = x := by
  simp [lifts,and_assoc]

theorem slice_same {x y : Level P m} (h : proj t x = proj t y) :
    slice X t x = slice X t y := by unfold slice; rw [h]

theorem center_mem {a : Level P m} (ha : a ∈ X) (t : ℕ) : a ∈ slice X t a :=
  mem_slice.mpr ⟨ha,rfl⟩

theorem lifts_nonempty {a : Level P m} (ha : a ∈ X) (t u : ℕ) : (lifts X t u a).Nonempty :=
  ⟨proj u a, mem_lifts.mpr ⟨a,ha,rfl,rfl⟩⟩

variable [NeZero P]

theorem lifts_card (h : t ≤ u) (X : Finset (Level P m)) (a : Level P m) :
    (lifts X t u a).card ≤ P^(u-t) := by
  rw [← card_range (P^(u-t))]
  apply card_le_card_of_injOn (fun x => x.val / P^t)
  · intro x _
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _),
      ← pow_add,Nat.sub_add_cancel h]
    exact x.val_lt
  · intro x hx y hy he
    obtain ⟨v,_,hv,rfl⟩ := mem_lifts.mp hx
    obtain ⟨w,_,hw,rfl⟩ := mem_lifts.mp hy
    have hh : proj t (proj u v) = proj t (proj u w) := by rw [proj_proj h,proj_proj h,hv,hw]
    have hm : (proj u v).val % P^t = (proj u w).val % P^t :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
    apply ZMod.val_injective
    change (proj u v).val / P^t = (proj u w).val / P^t at he
    exact (Nat.mod_add_div _ (P^t)).symm.trans (by rw [hm,he,Nat.mod_add_div])

theorem lifts_add (ht : t ≤ m) (hu : u ≤ m) (a b : Level P m) :
    lifts X t u a + lifts Y t u b ⊆ lifts (X+Y) t u (a+b) := by
  intro z hz
  obtain ⟨a₁,ha₁,b₁,hb₁,rfl⟩ := mem_add.mp hz
  obtain ⟨x,hx,hx',rfl⟩ := mem_lifts.mp ha₁
  obtain ⟨y,hy,hy',rfl⟩ := mem_lifts.mp hb₁
  exact mem_lifts.mpr ⟨x+y,add_mem_add hx hy, by rw [proj_add ht,proj_add ht,hx',hy'],
    proj_add hu _ _⟩

/-- All branches below a selected split acquire at least P^(s−1) different
lifts after P^s additions. The summands can have different parents. -/
theorem fill_splits {p e : ℕ} (hp : p.Prime) (he : P = p^e) (hs : 1 ≤ s)
    (ht : t+s ≤ m) (hb : Splits X t) :
    Filled (P^s • X) t (t+s) (P^(s-1)) := by
  have hn : 0 < P := Nat.pos_of_ne_zero (NeZero.ne _)
  have aux (k : ℕ) : Filled (k • X) t (t+s) (min (P^(s-1)) (k+1)) := by
    induction k with
    | zero =>
      intro a ha
      exact le_trans (min_le_right _ _) (card_pos.mpr (lifts_nonempty ha _ _))
    | succ k ih =>
      rw [succ_nsmul]
      intro z hz
      obtain ⟨a,ha,x,hx,rfl⟩ := mem_add.mp hz
      obtain ⟨y,hy,hxy,hd⟩ := hb x hx
      have hy' : proj (t+s) y ∈ lifts X t (t+s) x := mem_lifts.mpr ⟨y,hy,hxy,rfl⟩
      have hx' : proj (t+s) x ∈ lifts X t (t+s) x := mem_lifts.mpr ⟨x,hx,rfl,rfl⟩
      have hd' : proj (t+1) (y-x) ≠ 0 := by
        rw [proj_sub (by omega)]
        exact sub_ne_zero.mpr hd
      have hor := order_lower hp he hs _ hd'
      rw [proj_sub ht] at hor
      have hh := one_more (lifts_nonempty ha t (t+s)) hy' hx' hor
      have hl := ih a ha
      have hc : P^(s-1) ≤ p * P^(s-1) := Nat.le_mul_of_pos_left _ hp.pos
      exact (le_trans (by omega) hh).trans (card_le_card (lifts_add (by omega) ht a x))
  intro a ha
  exact le_trans (le_min le_rfl ((Nat.pow_le_pow_right hn (Nat.sub_le s 1)).trans
    (Nat.le_succ _))) (aux _ a ha)

end EvenPowerDigits.Dim
