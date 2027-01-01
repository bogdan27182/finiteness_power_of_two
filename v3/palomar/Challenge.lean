module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-! The first result is unconditional. The second isolates the analytic
estimates from Sections 5 and 6. The grouped weights are allowed to vary
with the block length. Only the displayed inequalities are required. -/

open Finset Filter
open scoped Classical
noncomputable section

namespace EvenPowerDigits
/-- Digit in position i, starting at zero on the right. -/
def digit (x i : ℕ) : ℕ := x / 10^i % 10
/-- Integers with j places from 0 to 4, including leading zeros. -/
def words (j : ℕ) :=
  (range (10^j)).filter fun w => ∀ i ∈ range j, digit w i < 5
/-- Words with prescribed residue modulo two to the word length. -/
def fiber (j : ℕ) (u : ℤ) := (words j).filter (fun w : ℕ => (2:ℤ)^j ∣ (w:ℤ) - u)
/-- Additive character exp(2πix). -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)
end EvenPowerDigits

namespace CountingV3
open EvenPowerDigits Real
namespace Completion
/-- Residues modulo the indicated power of five. -/
abbrev R5 (l : ℕ) := ZMod (5^l)
end Completion
open Completion
/-- Fourier sum over all allowed words of length s. -/
def digitProduct (s : ℕ) (y : ℝ) : ℂ :=
  ∑ w ∈ words s, e (y*w)
/-- Binary average Φ of the absolute digit sum. -/
def liftAbs (s : ℕ) (x : ℝ) : ℝ :=
  (∑ v ∈ range (2^s), ‖digitProduct s ((x+5^s*v)/10^s)‖) / 2^s
/-- Five permitted rows (ordinary rate, ordinary order, weighted order). -/
def listed (b u v : ℝ) : Prop :=
  (b = 4.431 ∧ u = 5.0668 ∧ v = 3.2034) ∨
  (b = 4.452 ∧ u = 4.9151 ∧ v = 3.2756) ∨
  (b = 4.479 ∧ u = 4.7379 ∧ v = 3.3702) ∨
  (b = 4.552 ∧ u = 4.3391 ∧ v = 3.5728) ∨
  (b = 4.6696 ∧ u = 3.86797 ∧ v = 3.82626)
namespace PairGrid
/-- One slope class modulo 5⁸. -/
abbrev Class := Finset (R5 8)
/-- Slopes in the class, allowing all slopes at lengths below eight. -/
def slopes (S : Class) (l : ℕ) : Finset (R5 l) :=
  univ.filter fun a => l < 8 ∨ (a.val:R5 8) ∈ S
/-- Sum of shifted lifts over one binary residue class of words. -/
def affine (a s : ℕ) (c : ℤ) (x : ℝ) :=
  ∑ w ∈ fiber s c, liftAbs s (x + ↑(a*w))
/-- Uniform affine growth bound for ordinary digits at unit slopes. -/
def Certificate (S : Class) (b H : ℝ) :=
  15^8 ≤ H ∧ ∀ {l s a : ℕ}, s ≤ l → ¬5 ∣ a → (a:R5 l) ∈ slopes S l →
    ∀ c x, affine a s c x ≤ H * exp (s*log b)
/-- Cover by five classes with their exponents and uniform affine bounds. -/
structure Classes where
  S : Fin 5 → Class
  b : Fin 5 → ℝ
  u : Fin 5 → ℝ
  v : Fin 5 → ℝ
  H : ℝ
  cover : ∀ a, ∃ i, a ∈ S i
  params : ∀ i, listed (b i) (u i) (v i)
  grid : ∀ i, Certificate (S i) (b i) H
end PairGrid

namespace Slope
variable {s : ℕ}
/-- Unit slope belonging to the prescribed class. -/
def good (S : PairGrid.Class) (a : R5 s) :=
  ¬5 ∣ a.val ∧ (a.val:R5 8) ∈ S
/-- Average over the residues modulo 5ˢ. -/
def av (f : R5 s → ℝ) := (∑ a, f a) / (5:ℝ)^s
/-- Normalized Lᵖ norm, applied only to nonnegative functions. -/
def N (p : ℝ) (f : R5 s → ℝ) := (av (fun a => (f a)^p))^(1/p)
/-- Translate of the lift by an arbitrary real shift. -/
def phi (s : ℕ) (x : ℝ) (a : R5 s) := liftAbs s (x+a.val)
/-- Uniform growth of the shifted moment, with a fixed multiplicative loss. -/
def Growth (p d : ℝ) :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℕ, ∀ x, N p (phi s x) ≤ B*d^s
/-- The three finite orders of the ordinary lift used in the proof. -/
def LiftData : Prop :=
  Growth 1 1.582161 ∧ Growth 2 (√2.56365) ∧ Growth 3.5 1.761024
end Slope
open Slope

namespace Weighted
/-- Six-place affine rate for each listed ordinary rate. -/
def rowBound (b : ℝ) :=
  if b = 4.431 then 5.316 else if b = 4.452 then 5.270 else
  if b = 4.479 then 5.215 else if b = 4.552 then 5.114 else (5.01223:ℝ)
/-- Finite polynomial with labeled frequencies and masses dominating the coefficients. -/
structure Alphabet where
  m : ℕ
  hm : 8 ≤ m
  size : ℕ
  hs : 0 < size
  val : Fin size → ℤ
  coef : Fin size → ℂ
  mass : Fin size → ℝ
  dominates : ∀ i, ‖coef i‖ ≤ mass i
namespace Alphabet
variable (A : Alphabet)
/-- Lowest digit of a label in base A.size. -/
def digit (v : ℕ) : Fin A.size := ⟨v%A.size,Nat.mod_lt _ A.hs⟩
/-- Number of labels for the complete blocks in s places. -/
def count (s : ℕ) := A.size^(s/A.m)
/-- Frequency of a product label, read in base ten to the block length. -/
def ix : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1, v => A.val (A.digit v) + 10^A.m * ix n (v/A.size)
/-- Product of the entries selected by the digits of a label. -/
def muls {R : Type} [Monoid R] (f : Fin A.size → R) : ℕ → ℕ → R
  | 0, _ => 1
  | n+1, v => f (A.digit v) * muls f n (v/A.size)
/-- Frequency represented by a label. Only s = A.m is needed here. -/
def valAt (s : ℕ) := A.ix (s/A.m)
/-- Product of the positive masses, a single mass when s = A.m. -/
def W (s : ℕ) := A.muls A.mass (s/A.m)
/-- Product of coefficients, a single coefficient when s = A.m. -/
def C (s : ℕ) := A.muls A.coef (s/A.m)
/-- Labels with a prescribed binary residue. -/
def words (s : ℕ) (c : ℤ) := (range (A.count s)).filter fun v => (2:ℤ)^s ∣ A.valAt s v - c
/-- Trigonometric polynomial with the indicated coefficients. -/
def poly (s : ℕ) (g : ℕ → ℂ) (x : ℝ) :=
  ∑ v ∈ range (A.count s), g v * e ((A.valAt s v:ℝ)*x)
/-- Polynomial of complex coefficients. -/
def polyC (s : ℕ) := A.poly s (A.C s)
/-- Polynomial of nonnegative weights. -/
def polyW (s : ℕ) := A.poly s fun v => (A.W s v:ℂ)
/-- Binary average of the modulus of the weight polynomial. -/
def lift (s : ℕ) (x : ℝ) :=
  (∑ v ∈ range (2^s), ‖A.polyW s ((x+5^s*v)/10^s)‖) / 2^s
/-- Real translate of the weighted lift. -/
def psi (s : ℕ) (x : ℝ) (a : R5 s) := A.lift s (x+a.val)
/-- Weighted affine sum with residue c and additional shift u. -/
def V (s : ℕ) (c : ℤ) (x : ℝ) (a u : R5 s) :=
  ∑ v ∈ A.words s c, A.W s v * phi s x (a*(A.valAt s v:R5 s)+u)
/-- Total mass in one binary residue class. -/
def massAt (s : ℕ) (c : ℤ) := ∑ v ∈ A.words s c, A.W s v
/-- Labels whose frequency is a multiple of ten to the block length. -/
def deleted :=
  (A.words A.m 0).filter fun w => (5:ℤ)^A.m ∣ A.valAt A.m w
/-- Pointwise domination of the modulus of the digit product. -/
def Major := ∀ x : ℝ, ‖digitProduct A.m x‖ ≤ ‖A.polyC A.m x‖
/-- The polynomial takes nonnegative real values. -/
def Positive := ∀ x : ℝ, A.polyC A.m x = ↑‖A.polyC A.m x‖
/-- Affine growth rate obtained with the third moment and the alias bound. -/
noncomputable def fiveRate : ℝ :=
  (5:ℝ)^(1/3:ℝ) * 1.711272 * (2.671:ℝ)^(2/3:ℝ)
end Alphabet
end Weighted

namespace Correlations
variable {α : Type*} [Fintype α]
/-- Unnormalized sum of cubes. -/
def cube (f : α → ℝ) := ∑ x, f x ^ 3
variable [CommRing α]
/-- Unnormalized cyclic autocorrelation. -/
def corr (f : α → ℝ) (d : α) := ∑ x, f x * f (x+d)
/-- Autocorrelation of the pointwise square. -/
def energy (f : α → ℝ) := corr fun x => f x ^ 2
end Correlations

namespace Projected
open Weighted Correlations
namespace Shape
/-- Multiplicity of a residue modulo 5ⁱ among words of carry c. -/
def counts (i : ℕ) (c : ℤ) (z : R5 i) : ℝ :=
  ((fiber i c).filter (fun v : ℕ => (v:R5 i) = z)).card
end Shape
namespace Law
/-- Prescribed binary residue zero and prescribed residue modulo 5ⁿ. -/
def target (n : ℕ) (u : ℤ) (z : R5 n) :=
  (2:ℤ)^n ∣ u ∧ (u:R5 n) = z
end Law
open Law Shape
/-- Uniform supremum bound for the lift. -/
def SupGrowth := ∃ B : ℝ, 1 ≤ B ∧ ∀ s x, liftAbs s x ≤ B * 2.500032^s
/-- Absolutely summable Fourier coefficients and a positive summable majorant. -/
structure Series where
  freq : ℕ → ℤ
  coef : ℕ → ℂ
  wt : ℕ → ℝ
  dom : ∀ i, ‖coef i‖ ≤ wt i
  summable : Summable wt
namespace Series
variable (F : Series)
/-- The series represents the absolute value of the digit sum. -/
def Fits (s : ℕ) := ∀ x : ℝ,
  (↑‖digitProduct s x‖:ℂ) = ∑' i, F.coef i * e ((F.freq i:ℝ)*(-x))
/-- Fourier transform of the mass sequence. -/
def weightPoly (x : ℝ) := ∑' i, (F.wt i:ℂ) * e ((F.freq i:ℝ)*x)
/-- Mass in a joint binary and quinary residue class, translated by c. -/
def total (s : ℕ) (c : ℤ) (z : R5 s) :=
  ∑' i, if target s (F.freq i-c) z then F.wt i else 0
/-- Mass in a prescribed binary class. -/
def mass (s : ℕ) (c : ℤ) :=
  ∑' i, if (2:ℤ)^s ∣ F.freq i-c then F.wt i else 0
/-- Mass-weighted affine sum of shifted ordinary lifts. -/
def value (s : ℕ) (c : ℤ) (x : ℝ) (a : R5 s) :=
  ∑' i, if (2:ℤ)^s ∣ F.freq i-c then F.wt i * phi s x (a*F.freq i+0) else 0
/-- Shifted binary average of the modulus of the mass transform. -/
def psi (s : ℕ) (x : ℝ) (a : R5 s) :=
  (∑ v ∈ range (2^s), ‖F.weightPoly ((x+a.val+5^s*v)/10^s)‖) / 2^s
/-- One-place Fourier representation and bound on each decimal residue. -/
def Digit (F : Series) := F.Fits 1 ∧ ∀ c z, F.total 1 c z ≤ 1.795
end Series
/-- Three correlation bounds at each positive multiple of five, with counting measure. -/
def CorrelationEstimate :=
  ∃ U : ℝ, 0 ≤ U ∧ ∀ r : ℕ, 0 < r → 5 ∣ r →
    (∀ c, cube (corr (counts r c)) ≤ U * 20.598^r) ∧
    (∀ x, cube (energy (phi r x)) ≤ 5^(4*r)*U * 428.878^r) ∧
    ∃ F : Series, F.Fits r ∧ ∀ c, cube (corr (F.total r c)) ≤ U * 33.896^r
/-- Upper bounds for weighted affine rates, in the order of the five rows. -/
def reported (b : ℝ) :=
  if b = 4.431 then 5.315921 else if b = 4.452 then 5.269750 else
  if b = 4.479 then 5.214930 else if b = 4.552 then 5.113276 else (5.012223:ℝ)
/-- Five-place estimates from the binary mass, lifted third moment and
decimal alias moment. The last line has exponent 3/2 and uses counting measure. -/
def FiveInputs :=
  ∃ B H d : ℝ, 0 ≤ B ∧ 0 ≤ H ∧ H^5 ≤ 7531.565*(1+0.000001)/32 ∧
    0 ≤ d ∧ d^15 ≤ 8431.491 ∧ ∀ m : ℕ, 8 ≤ m → 5 ∣ m →
    (∀ x, (∑ z, phi m x z ^ 3) ≤ B*(5*5.011372)^m) ∧
    ∃ F : Series, F.Fits m ∧ (∀ c, F.mass m c ≤ B*H^m) ∧
      (∀ x, Slope.N 3 (F.psi m x) ≤ B*d^m) ∧
      (∀ c, (∑ z, F.total m c z ^ (1.5:ℝ)) ≤ B*2.671^m)
/-- Six-place estimates on a slope class. A represents the product of
the majorants, with a separate label for each choice of frequencies. -/
def SixInputs (S : PairGrid.Class) (b : ℝ) :=
  ∃ B H d : ℝ, 0 ≤ H ∧ H^6 ≤ 21627.573*(1+0.000020027)/64 ∧
    0 ≤ d ∧ d^21 ≤ 254591 ∧ ∀ m : ℕ, 8 ≤ m → 6 ∣ m →
    ∃ A : Alphabet, A.m = m ∧ A.Positive ∧ A.Major ∧
      (∀ v ∈ A.deleted, A.valAt A.m v = 0) ∧
      (∑ v ∈ A.deleted, A.W A.m v) ≤ 1.670547^A.m ∧
      (∀ c, A.massAt A.m c ≤ B*H^A.m) ∧
      (∀ x, Slope.N 3.5 (A.psi A.m x) ≤ B*d^A.m) ∧
      (∀ a : R5 A.m, good S a → ∀ c x, A.V A.m c x a 0 ≤ B*(reported b)^A.m)
/-- The analytic hypotheses at the rates used in Appendices B through E.
Their validity for all lengths is assumed in the individual estimate. -/
def NumericalInputs :=
  LiftData ∧ SupGrowth ∧ (∃ F : Series, F.Digit) ∧ FiveInputs ∧ CorrelationEstimate ∧
  ∃ G : PairGrid.Classes, ∀ i, SixInputs (G.S i) (G.b i)
end Projected
end CountingV3
end

namespace DecimalPowers

/-- For any fixed budget of odd decimal digits, the number of admissible
indices is bounded by a constant times X^0.497853 for all but o(X)
positive steps up to X that are coprime to five. One exceptional set
works for every translate and every multiplier coprime to five. -/
theorem most_steps (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ ε * X ∧
        ∀ a ∈ Icc 1 ⌊X⌋₊, ¬ 5 ∣ a → a ∉ bad →
          ∀ m : ℕ, ¬ 5 ∣ m → ∀ b : ℤ,
            (((Icc 1 ⌊X⌋₊).filter fun j : ℕ =>
              1 ≤ b + (a:ℤ)*j ∧
              ((10:ℕ).digits (m * 2^(b+(a:ℤ)*j).toNat)).countP
                (fun d => decide (Odd d)) ≤ K).card : ℝ) ≤ C * X^(0.497853:ℝ) := by
  sorry

/-- Conditional individual estimate. For each fixed K, at most C X^0.504513
positive exponents up to X have at most K odd decimal digits in 2^n.
The constant may depend on K. The case K = 0 requires every digit to be even. -/
theorem individual (h : CountingV3.Projected.NumericalInputs) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (((Icc 1 ⌊X⌋₊).filter fun n =>
        ((10:ℕ).digits (2^n)).countP (fun d => decide (Odd d)) ≤ K).card : ℝ)
        ≤ C * X^(0.504513:ℝ) := by
  sorry

end DecimalPowers
