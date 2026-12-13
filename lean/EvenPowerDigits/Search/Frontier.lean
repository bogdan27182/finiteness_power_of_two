import EvenPowerDigits.Search.Direct
import EvenPowerDigits.Tables.Filtered

namespace EvenPowerDigits.Search.Recipes


open Finset Lift

/-!
Section 8 starts at a single root with period one. Every later
frontier consists of least nonnegative exponent representatives.
The second component of a state may cache a modular power. The
optional filter can bound the number of nonzero base-five digits.
-/

def stepSize : ℕ → ℕ
  | 0 => 1
  | j+1 => period (j+1)

def choices : ℕ → ℕ
  | 0 => 4
  | _+1 => 5

def nextExp (j e d : ℕ) := e + stepSize j * d

def Valid (N j e : ℕ) : Prop :=
  match j with
  | 0 => e = 0
  | k+1 => Node N (k+1) e

variable {N j k e d z : ℕ}

theorem extend_iff (he : Valid N j e) (hd : d < choices j) :
    Valid N (j+1) (nextExp j e d) ↔
      digit (R (j+1) (nextExp j e d)) j < 5 ∧ nextExp j e d ≤ N := by
  cases j with
  | zero =>
    change e = 0 at he
    subst e
    simp only [nextExp, stepSize, one_mul, zero_add, Valid]
    constructor
    · exact fun hn => ⟨hn.good 0 (by decide),hn.cap⟩
    rintro ⟨h,hN⟩
    exact ⟨hd,hN,fun i hi => by rw [show i = 0 by omega];exact h⟩
  | succ j =>
    exact Node.lift he (by omega) hd

theorem predecessor (hn : Valid N (j+1) z) :
    ∃ e d, Valid N j e ∧ d < choices j ∧ nextExp j e d = z ∧
      (j = 0 ∨ e = z % period j) := by
  cases j with
  | zero =>
    exact ⟨0,z,rfl,Node.range hn,by simp [nextExp,stepSize],.inl rfl⟩
  | succ j =>
    change Node N (j+1+1) z at hn
    have hz := hn.range
    rw [P_next (Nat.succ_pos j),mul_comm] at hz
    refine ⟨z % period (j+1),z / period (j+1),hn.parent (by omega) (Nat.le_succ _),?_,
      Nat.mod_add_div _ _,.inr rfl⟩
    exact (Nat.div_lt_iff_lt_mul (P_pos _)).mpr hz

structure Rule where
  start : ℕ
  step : ℕ → ℕ → ℕ → ℕ → Bool × ℕ

structure Correct (A : Rule) (code : ℕ → ℕ → ℕ) : Prop where
  start : A.start = code 0 0
  step : ∀ j < 80, ∀ e d, d < choices j →
    A.step j e (code j e) d =
      (decide (digit (R (j+1) (nextExp j e d)) j < 5),code (j+1) (nextExp j e d))

structure Hereditary (allow : ℕ → Bool) : Prop where
  zero : allow 0 = true
  down : ∀ j e, allow e = true → allow (e % period j) = true

def Rule.children (A : Rule) (allow : ℕ → Bool) (N j : ℕ) (u : ℕ × ℕ) :=
  ((range (choices j)).filter fun d =>
    let z := nextExp j u.1 d
    z ≤ N ∧ allow z = true ∧ (A.step j u.1 u.2 d).1 = true).image fun d =>
      (nextExp j u.1 d,(A.step j u.1 u.2 d).2)

def Rule.frontier (A : Rule) (allow : ℕ → Bool) (N : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0,A.start)}
  | j+1 => (A.frontier allow N j).biUnion (A.children allow N j)

variable {A : Rule} {code : ℕ → ℕ → ℕ} {allow : ℕ → Bool}

theorem Correct.children (ha : Correct A code) (hj : j < 80) (he : Valid N j e) :
    (z,k) ∈ A.children allow N j (e,code j e) ↔
      (∃ d < choices j, nextExp j e d = z) ∧ Valid N (j+1) z ∧
        allow z = true ∧ k = code (j+1) z := by
  simp only [Rule.children,mem_image,mem_filter,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨d,⟨hd,hN,hw,hg⟩,rfl,rfl⟩
    rw [ha.step j hj e d hd] at hg ⊢
    exact ⟨⟨d,hd,rfl⟩,(extend_iff he hd).mpr ⟨of_decide_eq_true hg,hN⟩,hw,rfl⟩
  rintro ⟨⟨d,hd,rfl⟩,hz,hw,rfl⟩
  obtain ⟨hg,hN⟩ := (extend_iff he hd).mp hz
  refine ⟨d,?_⟩
  rw [ha.step j hj e d hd]
  exact ⟨⟨hd,hN,hw,decide_eq_true hg⟩,rfl,rfl⟩

theorem Correct.frontier (ha : Correct A code) (hw : Hereditary allow) (hj : j ≤ 80) :
    (z,k) ∈ A.frontier allow N j ↔ Valid N j z ∧ allow z = true ∧ k = code j z := by
  induction j generalizing z k with
  | zero =>
    simp only [Rule.frontier,mem_singleton,Prod.mk.injEq,Valid,ha.start]
    exact ⟨by rintro ⟨rfl,rfl⟩;exact ⟨rfl,hw.zero,rfl⟩,
      by rintro ⟨rfl,_,rfl⟩;exact ⟨rfl,rfl⟩⟩
  | succ j ih =>
    rw [Rule.frontier,mem_biUnion]
    constructor
    · rintro ⟨⟨e,v⟩,he,hc⟩
      obtain ⟨hv,_,rfl⟩ := (ih (by omega)).mp he
      exact ((ha.children hj hv).mp hc).2
    rintro ⟨hz,hwz,rfl⟩
    obtain ⟨e,d,he,hd,heq,hr⟩ := predecessor hz
    refine ⟨(e,code j e),(ih (by omega)).mpr ⟨he,?_,rfl⟩,
      (ha.children hj he).mpr ⟨⟨d,hd,heq⟩,hz,hwz,rfl⟩⟩
    rcases hr with rfl|rfl
    · change e = 0 at he
      exact he.symm ▸ hw.zero
    exact hw.down _ _ hwz

def Rule.level (A : Rule) (allow : ℕ → Bool) (N j : ℕ) :=
  (A.frontier allow N j).image Prod.fst

theorem Correct.level (ha : Correct A code) (hw : Hereditary allow) (hj : j ≤ 80) :
    z ∈ A.level allow N j ↔ Valid N j z ∧ allow z = true := by
  rw [Rule.level,mem_image]
  constructor
  · rintro ⟨⟨e,k⟩,he,h⟩
    change e = z at h
    subst e
    obtain ⟨hv,hb,_⟩ := (ha.frontier hw hj).mp he
    exact ⟨hv,hb⟩
  rintro ⟨hv,hb⟩
  exact ⟨(z,code j z),(ha.frontier hw hj).mpr ⟨hv,hb,rfl⟩,rfl⟩

def allExponents (_ : ℕ) := true

theorem all_allowed : Hereditary allExponents := ⟨rfl,fun _ _ _ => rfl⟩

theorem Correct.level_eq (ha : Correct A code) (N : ℕ) (hj : 0 < j) (hj' : j ≤ 80) :
    A.level allExponents N j = nodes N j := by
  ext z
  rw [ha.level all_allowed hj',mem_nodes,and_iff_left (show allExponents z = true from rfl)]
  cases j
  · omega
  rfl

def sparse (H e : ℕ) := decide (weightFive (e/4) ≤ H)

theorem sparse_allowed (H : ℕ) : Hereditary (sparse H) := by
  refine ⟨by simp [sparse,weightFive],fun j e he => ?_⟩
  exact decide_eq_true ((Table.weight_parent j e).trans (of_decide_eq_true he))

open scoped Classical in
theorem Correct.states_eq (ha : Correct A code) {w H : ℕ} (hw : w ≤ H)
    (hj : 0 < j) (hj' : j ≤ 80) (b : Bool) :
    (A.level (sparse H) Table.ceiling j).filter (Table.keep j w b) = Table.states j w b := by
  classical
  ext z
  rw [Table.states,mem_filter,mem_filter,ha.level (sparse_allowed _) hj',mem_nodes]
  have hv : Valid Table.ceiling j z ↔ Node Table.ceiling j z := by cases j <;> first | rfl | omega
  rw [hv]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,decide_eq_true (h.2.1.le.trans hw)⟩,h.2⟩⟩

end EvenPowerDigits.Search.Recipes
