import Langlands.Stabilization.Vanishing.RelativeComparison
import Mathlib.Data.Fintype.BigOperators

/-! # The normalized global product with a changing base pair -/

noncomputable section
open Langlands.Endoscopy.TwistedConjugacy Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

universe u v w

/-- One local comparison at a place in `V`. The three relative factors are
computed on the original, intermediate, and shifted pairs of tori. -/
structure LocalComparison (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    {Z : Type v} [CommGroup Z] (z : Z) (χ : Z →* ℂˣ) (old new between : ℂˣ) where
  X : TorusLeg Γ
  Y : TorusLeg Γ
  W : TorusLeg Γ
  a : RelativeInvariant X Y
  b : RelativeInvariant Y W
  c : RelativeInvariant X W
  d : TripleInvariant a b c
  p : AdjointProjection c Z
  frame : FramePairing p
  character : frame.kot (lcClass frame.u frame.continuous) = χ
  shifted : fixedGroup Γ c.U.dual
  shift : p.Shift z shifted
  original : old = a.value
  translated : new = c.U.pair c.invClass shifted
  intermediate : between = b.value

/-- The two splittings at an outside place. The quotient of their factors
of type I is constant on admissible local base pairs. -/
structure SplittingValues (globalI compactI : ℂˣ) where
  Base : Type u
  point : Base
  globalValue : Base → ℂˣ
  compactValue : Base → ℂˣ
  global_eq : globalI = globalValue point
  compact_eq : compactI = compactValue point
  constant : ∀ x y, globalValue x / compactValue x = globalValue y / compactValue y

/-- The local base pairs coming from the common endoscopic Levi admit
both splittings, with factors of type I restricted from that Levi. -/
structure OutsideComparison (oldI oldK newI newK : ℂˣ) where
  old : SplittingValues.{u} oldI oldK
  new : SplittingValues.{u} newI newK
  LeviBase : Type u
  regular : LeviBase
  toOld : LeviBase → old.Base
  toNew : LeviBase → new.Base
  global_levi : ∀ r, old.globalValue (toOld r) = new.globalValue (toNew r)
  compact_levi : ∀ r, old.compactValue (toOld r) = new.compactValue (toNew r)

/-- Single and relative adelic classes and evaluations at fixed dual points.
`left` and `right` are the two induced maps on adelic cohomology. -/
structure AdelicComparison (d₁ d₂ product : ℂˣ) where
  T₁ : Type u
  T₂ : Type u
  U : Type u
  [group₁ : CommGroup T₁]
  [group₂ : CommGroup T₂]
  [groupU : CommGroup U]
  μ₁ : T₁
  μ₂ : T₂
  left : T₁ →* U
  right : T₂ →* U
  pair₁ : T₁ →* ℂˣ
  pair₂ : T₂ →* ℂˣ
  pair : U →* ℂˣ
  natural_left : ∀ x, pair (left x) = pair₁ x
  natural_right : ∀ y, pair (right y) = pair₂ y
  first : d₁ = pair₁ μ₁
  second : d₂ = pair₂ μ₂
  local_global : product = pair (left μ₁⁻¹ * right μ₂)

attribute [instance] AdelicComparison.group₁ AdelicComparison.group₂ AdelicComparison.groupU

/-- The pieces of (9.5) and (9.6) at a matching pair, with the original
embedding on the endoscopic Levi fixed. The three entries in order are
I, II, and III₂. `O` contains the exceptional places outside `V`. -/
structure FactorProduct (I O : Type*) where
  base : I → Fin 3 → ℂˣ
  outside : O → Fin 3 → ℂˣ
  relative : I → ℂˣ
  absolute : O → ℂˣ
  compactI : O → ℂˣ
  d : ℂˣ

variable {I O : Type*} [Fintype I] [Fintype O]

namespace FactorProduct
variable (P : FactorProduct I O)

/-- The three rational base point product formulas. -/
def Rational : Prop := ∀ k, (∏ i, P.base i k) * (∏ o, P.outside o k) = 1

/-- The absolute outside factor for the hyperspecial splitting. -/
def compact (o : O) := P.compactI o * P.outside o 1 * P.absolute o * P.outside o 2

/-- The canonical absolute factor at `V`, evaluated using the global base pair. -/
def value (N : I → Fin 3 → ℂˣ) :=
  (∏ i, ((∏ k, N i k / P.base i k) * P.relative i)) * P.d⁻¹ * (∏ o, P.compact o)⁻¹

/-- The part left in (9.8) after the fixed numerator and splitting change. -/
def residual := (∏ i, P.relative i) * (∏ o, P.absolute o)⁻¹ * P.d⁻¹

end FactorProduct

/-- The portion of Lemma 9.2 following passage to a common extension and
restriction of the three numerators to the fixed endoscopic Levi. -/
def FactorProductStatement {I O : Type w} [Fintype I] [Fintype O]
    (Γ : I → Type u) [∀ i, Group (Γ i)] [∀ i, TopologicalSpace (Γ i)]
    (Z : I → Type v) [∀ i, CommGroup (Z i)] (z : ∀ i, Z i) (χ : ∀ i, Z i →* ℂˣ)
    (P Q : FactorProduct I O) (_hp : P.Rational) (_hq : Q.Rational)
    (R : I → ℂˣ) (_local : ∀ i, LocalComparison (Γ i) (z i) (χ i) (P.relative i) (Q.relative i) (R i))
    (_outside : ∀ o, OutsideComparison.{u} (P.outside o 0) (P.compactI o) (Q.outside o 0) (Q.compactI o))
    (_adelic : AdelicComparison.{u} P.d Q.d ((∏ i, R i) * ∏ o, P.absolute o / Q.absolute o)) : Prop :=
  (∏ i, R i) * (∏ o, Q.absolute o)⁻¹ * Q.d⁻¹ = (∏ o, P.absolute o)⁻¹ * P.d⁻¹ ∧
  Q.residual = (∏ i, χ i (z i))⁻¹ * P.residual ∧
  ∀ N, Q.value N = (∏ i, χ i (z i))⁻¹ * P.value N

end Langlands.Stabilization.Vanishing
