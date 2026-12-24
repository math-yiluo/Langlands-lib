import Langlands.Stabilization.StandardModel.WeylRegrouping
import Langlands.Stabilization.StandardModel.EndoscopicRegrouping
import Langlands.Stabilization.Global.HeckeSplit

/-! # From individual Levi traces and stable values to the lifted sums -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.StandardModel

open Global HeckeSpectrum Coefficient

universe u v w k r i

namespace LevelSums

section Proper

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] [Fintype M] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ)

/-- Levi parameters in each orbit, paired with regular Weyl elements. -/
abbrev Regular := Σ l : Y.L, (Y.Γ l ⧸ Y.stab l) × {w : W // d w ≠ 0}

/-- Value before the two factors of the trace formula coefficient. -/
def unweighted (w : W) : ℂ :=
  (Fintype.card M : ℂ)⁻¹ * ∑ j, r₀ w * ε w j * a w j

/-- The map to rational regular classes with the two geometric identifications
and the expansion of the selected trace for each class. -/
structure ProperAt where
  toPair : Regular Y d → H.family.Pair
  order : ∀ p, weylOrder (AdelicGroupPoints.rationalSubgroup F X.G)
    (H.family.levi (toPair p).1).MF = Nat.card (Y.Γ p.1)
  determinant : ∀ p, |(H.family.levi (toPair p).1).classDet (toPair p).2.val| =
    (d p.2.2.val : ℝ)
  trace : ∀ j, HasSum (fun a : T => H.proper J f j a.val)
    (∑ p with toPair p = j, unweighted r₀ ε a p.2.2.val)

end Proper

section Endoscopic

variable {E : Type i} (U : Finset E) (iota value : E → ℂ) (L : Type u) [Fintype L]
    {I : Type} [Group I] {Y : Type v} [Fintype Y] (B : Y → EndoscopicRegrouping.Orbit.{w} I)
    (σ : Sigma) (κ : ℕ) (ε a : Y → ℂ)

/-- The separate datum and parameter classes over each ambient lift. -/
abbrev Pairs := L × (Σ y, (B y).Out ⧸ (B y).outer)

/-- The expected stable contribution of one parameter. -/
def expected (y : Y) : ℂ :=
  (componentOrder (B y).H : ℂ)⁻¹ * σ (neutral (B y).H) * ε y * a y

/-- The datum coefficient and expansion of each stable contribution. The
finite active sum is extended by zero away from its index set. -/
structure StableAt where
  datum : Pairs L B → E
  coefficient : ∀ p, iota (datum p) = (κ : ℂ)⁻¹ * (Nat.card (B p.2.1).Z : ℂ)⁻¹ *
    (Nat.card (B p.2.1).Out : ℂ)⁻¹
  stable : ∀ e, (if e ∈ U then value e else 0) =
    ∑ p with datum p = e, expected B σ ε a p.2.1

/-- Restoring the prediction at the identity datum. -/
def replace (e₀ : E) (m : ℂ) (e : E) : ℂ := if e = e₀ then m else value e

end Endoscopic

/-- Proper terms when no ambient prediction remains to be restored. -/
def Spectral : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    [Fintype K] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] [Fintype M] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ),
    ProperAt H J T f Y d r₀ ε a → H.remainder J T f = WeylRegrouping.lifted Y d r₀ ε a

/-- Active sums with direct predictions or a single restored prediction. -/
def Stable : Prop :=
  ∀ {E : Type i} (U : Finset E) (iota value : E → ℂ) (L : Type u) [Fintype L]
    {I : Type} [Group I] {Y : Type v} [Fintype Y] (B : Y → EndoscopicRegrouping.Orbit.{w} I)
    (σ : Sigma) (κ : ℕ) (ε a : Y → ℂ),
    (StableAt U iota value L B σ κ ε a →
      ∑ e ∈ U, iota e * value e = EndoscopicRegrouping.lifted B L σ κ ε a) ∧
    ∀ e₀ ∈ U, iota e₀ = 1 → ∀ m : ℂ, StableAt U iota (replace value e₀ m) L B σ κ ε a →
      (∑ e ∈ U, iota e * value e) - value e₀ + m = EndoscopicRegrouping.lifted B L σ κ ε a

end LevelSums

def LevelSumsStatement : Prop := LevelSums.Spectral.{u,v,k,r} ∧ LevelSums.Stable.{u,v,w,i}

end Langlands.Stabilization.StandardModel
