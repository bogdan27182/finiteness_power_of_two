import CountingV3.Pointwise

namespace CountingV3.Slope
noncomputable section
open Real Finset Filter EvenPowerDigits Completion
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1500000

/-! Uniform measures on residue groups. The moment bounds below use
the same normalization at all levels, including the trivial group. -/

variable {i j s : ℕ}

def av (f : R5 s → ℝ) := (∑ a, f a) / (5:ℝ)^s
def N (p : ℝ) (f : R5 s → ℝ) := (av (fun a => (f a)^p))^(1/p)

theorem av_const (s : ℕ) (c : ℝ) : av (fun _ : R5 s => c) = c := by
  simp [av, ZMod.card]

theorem av_nonneg {f : R5 s → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun a _ => hf a) (by positivity)

theorem av_mono {f g : R5 s → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem av_add (f g : R5 s → ℝ) : av (fun i => f i + g i) = av f + av g := by
  rw [av,sum_add_distrib,add_div]; rfl

theorem av_mul (c : ℝ) (f : R5 s → ℝ) : av (fun i => c*f i) = c*av f := by
  rw [av,← mul_sum,mul_div_assoc]; rfl

theorem av_sum {α : Type} (t : Finset α) (f : α → R5 s → ℝ) :
    av (fun a => ∑ w ∈ t, f w a) = ∑ w ∈ t, av (f w) := by
  simp only [av,← sum_div]
  rw [sum_comm]

theorem av_perm (e : Equiv.Perm (R5 s)) (f : R5 s → ℝ) : av (fun a => f (e a)) = av f := by
  rw [av,Equiv.sum_comp]; rfl

variable {p b : ℝ} {f g : R5 s → ℝ}
theorem nn (p : ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ N p f :=
  rpow_nonneg (av_nonneg fun a => rpow_nonneg (hf a) _) _

theorem N_pow (hp : 0 < p) (hf : ∀ a, 0 ≤ f a) :
    N p f ^ p = av (fun a => (f a)^p) := by
  rw [N,one_div,rpow_inv_rpow (av_nonneg fun a => rpow_nonneg (hf a) _) hp.ne']

theorem N_le (hp : 0 < p) (hf : ∀ a, 0 ≤ f a) (hb : 0 ≤ b) :
    N p f ≤ b ↔ av (fun a => (f a)^p) ≤ b^p := by
  rw [← N_pow hp hf,rpow_le_rpow_iff (nn p hf) hb hp]

theorem N_sq (hf : ∀ a, 0 ≤ f a) (hb : 0 ≤ b) :
    N 2 f ≤ b ↔ av (fun a => (f a)^2) ≤ b^2 := by
  simpa only [Real.rpow_two] using N_le (by norm_num : (0:ℝ) < 2) hf hb

theorem N_const (hp : 0 < p) (s : ℕ) (hb : 0 ≤ b) : N p (fun _ : R5 s => b) = b := by
  rw [N,av_const,one_div,rpow_rpow_inv hb hp.ne']

theorem N_mono (hp : 0 < p) (hf : ∀ a, 0 ≤ f a) (h : ∀ a, f a ≤ g a) :
    N p f ≤ N p g :=
  rpow_le_rpow (av_nonneg fun a => rpow_nonneg (hf a) _)
    (av_mono fun a => rpow_le_rpow (hf a) (h a) hp.le) (by positivity)

theorem N_mul (hp : 0 < p) (hb : 0 ≤ b) (hf : ∀ a, 0 ≤ f a) :
    N p (fun i => b*f i) = b*N p f := by
  unfold N
  rw [show (fun i => (b*f i)^p) = fun i => b^p * f i^p from funext fun i => Real.mul_rpow hb (hf i)]
  rw [av_mul,Real.mul_rpow (by positivity) (av_nonneg fun i => rpow_nonneg (hf i) _),
    one_div,rpow_rpow_inv hb hp.ne']

theorem N_add (hp : 1 ≤ p) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    N p (fun i => f i+g i) ≤ N p f + N p g := by
  have hn (u : R5 s → ℝ) (hu : ∀ i, 0 ≤ u i) :
      N p u = (∑ i, u i ^ p)^(1/p) / ((5:ℝ)^s)^(1/p) :=
    Real.div_rpow (sum_nonneg fun i _ => rpow_nonneg (hu i) _) (by positivity) _
  rw [hn _ (fun i => add_nonneg (hf i) (hg i)),hn _ hf,hn _ hg,← add_div]
  exact div_le_div_of_nonneg_right (Real.Lp_add_le_of_nonneg univ hp
    (fun i _ => hf i) (fun i _ => hg i)) (by positivity)

theorem N_sum {α : Type} (hp : 1 ≤ p) (t : Finset α) (F : α → R5 s → ℝ)
    (hF : ∀ a ∈ t, ∀ i, 0 ≤ F a i) :
    N p (fun i => ∑ a ∈ t, F a i) ≤ ∑ a ∈ t, N p (F a) := by
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty,N_const (zero_lt_one.trans_le hp) _ le_rfl,le_refl]
  | @insert a t ha ih =>
    simp only [forall_mem_insert] at hF
    simp only [sum_insert ha]
    exact (N_add hp hF.1 (fun i => sum_nonneg fun x hx => hF.2 x hx i)).trans
      (add_le_add le_rfl (ih hF.2))

theorem N_perm (p : ℝ) (e : Equiv.Perm (R5 s)) (f : R5 s → ℝ) :
    N p (fun i => f (e i)) = N p f := by
  unfold N
  rw [av_perm e (fun i => f i ^ p)]

def pack (a : R5 i) (u : R5 j) : R5 (i+j) := ↑(a.val + 5^i*u.val)

theorem pack_val (a : R5 i) (u : R5 j) :
    (pack a u).val = a.val + 5^i*u.val := by
  apply ZMod.val_cast_of_lt
  rw [pow_add,mul_comm (5^i) (5^j),← Nat.div_lt_iff_lt_mul (by positivity : 0 < 5^i)]
  rw [show (a.val+5^i*u.val)/5^i = u.val from ((Nat.div_mod_unique (by positivity : 0 < 5^i)).mpr ⟨rfl,a.val_lt⟩).1]
  exact u.val_lt

theorem av_pack (f : R5 (i+j) → ℝ) :
    av f = av (fun a : R5 i => av (fun u : R5 j => f (pack a u))) := by
  simp only [av,← sum_div,div_div,pow_add,mul_comm ((5:ℝ)^j)]
  congr 1
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => pack p.1 p.2)
    (fun x _ => ((x.val:R5 i),(↑(x.val/5^i):R5 j))) (by simp) (by simp) ?_ ?_ (by simp)
  · rintro ⟨a,u⟩ _
    have h : (a.val+5^i*u.val)/5^i = u.val ∧ (a.val+5^i*u.val)%5^i = a.val :=
      (Nat.div_mod_unique (by positivity)).mpr ⟨rfl,a.val_lt⟩
    simp only [pack_val,h.1,ZMod.natCast_zmod_val]
    exact Prod.ext (ZMod.val_injective _ ((ZMod.val_natCast ..).trans h.2)) rfl
  · intro x _
    have hh : x.val/5^i < 5^j := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]; exact x.val_lt
    rw [pack,ZMod.val_cast_of_lt hh,ZMod.val_natCast,Nat.mod_add_div,ZMod.natCast_zmod_val]

end
end CountingV3.Slope
