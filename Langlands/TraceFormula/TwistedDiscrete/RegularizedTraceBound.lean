import Langlands.Analysis.OperatorTrace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # A trace bound on the locus of absolute summability -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis.OperatorIdeals

universe u

/-- The dimension, negative elliptic power and one norm for each adjacent pair. -/
def regularizedWeight {J V : Type*} {m : ℕ} (s : Fin m → V → ℝ) (d : J → ℝ)
    (u : J → V → ℝ) (g : J → Fin m → ℝ → ℝ) (k : ℕ) (j : J) (x : V) : ℝ :=
  d j / u j x ^ k * ∏ i, g j i (s i x)

/-- The conclusions used in scalar integration. Extension by zero concerns only
measurability. The bounds refer to the actual operator on the summable locus. -/
def RegularizedTraceBound (J : Type*) [Countable J]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : Type*) [NormedAddCommGroup V] [MeasurableSpace V]
    {m : ℕ} (s : Fin m → V → ℝ) (D d : J → ℝ) (u : J → V → ℝ)
    (g : J → Fin m → ℝ → ℝ) (k : ℕ) (p : ℝ) (T : V → H →L[ℂ] H) : Prop :=
  let w := regularizedWeight s d u g k
  let S := {x | Summable (fun j => w j x)}
  0 ≤ p ∧ (∀ j, 1 ≤ D j) ∧ (∀ j, 0 ≤ d j) ∧ (∀ j i t, 0 ≤ g j i t) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ j x, D j + ‖x‖ ^ 2 ≤ C * u j x) ∧
  (∀ j, Measurable (w j)) ∧ MeasurableSet S ∧
  Measurable (S.indicator fun x => operatorTrace (T x)) ∧
  (∀ x ∈ S, IsTraceClass (T x)) ∧
  ∀ {ι : Type u} (b : HilbertBasis ι ℂ H),
    Measurable (S.indicator fun x => traceNormIn b (T x)) ∧
    Measurable (S.indicator fun x => traceIn b (T x)) ∧
    (∀ i, Measurable (S.indicator fun x => inner ℂ (b i) (T x (b i)))) ∧
    ∀ x ∈ S, 0 ≤ traceNormIn b (T x) ∧ traceNormIn b (T x) ≤ (∑' j, w j x) * p

/-- Extend a block endomorphism by zero on the orthogonal complement. -/
def extendBlock {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : Submodule ℂ H) [FiniteDimensional ℂ B] (A : B →L[ℂ] B) : H →L[ℂ] H :=
  B.subtypeL.comp (A.comp B.orthogonalProjectionOnto)

/-- Sum in operator norm, with `u` equal to the square of the elliptic eigenvalue
in the application. The totalized `tsum` is only used on the summable locus. -/
def regularizedSum {J H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : J → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (B j)]
    (A : ∀ j, V → B j →L[ℂ] B j) (u : J → V → ℝ) (k : ℕ) (x : V) : H →L[ℂ] H :=
  ∑' j, (((u j x ^ k)⁻¹ : ℝ) : ℂ) • extendBlock (B j) (A j x)

/-- A weakly continuous bounded factor on the right suffices. The summands
need only have the indicated finite-dimensional supports. -/
def RegularizedSumEstimateStatement : Prop :=
  ∀ (J : Type*) [Countable J]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H]
    (V : Type*) [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {m : ℕ} (s : Fin m → V → ℝ) (D : J → ℝ) (u : J → V → ℝ)
    (g : J → Fin m → ℝ → ℝ) (k : ℕ) (p : ℝ)
    (B : J → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (B j)]
    (A : ∀ j, V → B j →L[ℂ] B j) (R : V → H →L[ℂ] H),
    0 ≤ p → (∀ j, 1 ≤ D j) → (∀ j i t, 0 ≤ g j i t) →
    (∃ C : ℝ, 0 < C ∧ ∀ j x, D j + ‖x‖ ^ 2 ≤ C * u j x) →
    (∀ i, Continuous (s i)) → (∀ j, Continuous (u j)) → (∀ j i, Continuous (g j i)) →
    (∀ j, Continuous (A j)) → (∀ j x, ‖A j x‖ ≤ ∏ i, g j i (s i x)) →
    (∀ a b : H, Continuous fun x => inner ℂ a (R x b)) → (∀ x, ‖R x‖ ≤ p) →
    let d := fun j => (Module.finrank ℂ (B j) : ℝ)
    (∀ x, Summable (fun j => regularizedWeight s d u g k j x) →
      HasSum (fun j => (((u j x ^ k)⁻¹ : ℝ) : ℂ) • extendBlock (B j) (A j x))
        (regularizedSum B A u k x)) ∧
    RegularizedTraceBound J H V s D d u g k p (fun x => (regularizedSum B A u k x).comp (R x))


end Langlands.TraceFormula.TwistedDiscrete
