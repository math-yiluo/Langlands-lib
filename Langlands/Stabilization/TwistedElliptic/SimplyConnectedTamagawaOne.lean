import Langlands.Stabilization.TwistedElliptic.RationalGaugeLevels
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # A single rectangle test for Tamagawa number one -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

namespace TraceDensity

/-- Mass of the closed unit ball in the same measure as `additiveBall`. -/
def additiveUnitMass (K : Type u) [NontriviallyNormedField K] [ProperSpace K]
    (d : ℕ) : ℝ :=
  letI := borel (Fin d → K)
  letI : BorelSpace (Fin d → K) := ⟨rfl⟩
  (Measure.addHaar (Metric.closedBall (0 : Fin d → K) 1)).toReal

/-- Factor to divide out of a local gauge mass for closed unit ball normalization. -/
def gaugeUnitMass {F : Type u} [Field F] [NumberField F] (d : ℕ) : Place F → ℝ
  | .inl w =>
    letI : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    letI := (ChartField.infinitePlace w).1
    additiveUnitMass w.Completion d
  | .inr v =>
    letI : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    letI := (ChartField.finitePlace v).1
    additiveUnitMass (FiniteCompletion F v) d

/-- The additive covolume constant for closed unit balls of mass one. -/
def unitBallCovolume (F : Type u) [Field F] [NumberField F] : ℝ :=
  Real.sqrt |(NumberField.discr F : ℝ)| /
    (2 ^ NumberField.InfinitePlace.nrRealPlaces F *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces F)

end TraceDensity

/-- Independence from all level choices for a fixed connected reductive group. -/
def GaugeLevelIndependenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a b : GaugeLevel A d), ∀ᶠ s in atTop, a.volume s = b.volume s

/-- Absolute volume theorem with one choice of level and domain per group. -/
def SimplyConnectedTamagawaOneStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))},
    IsSimplyConnected A → ∃ (d : ℕ) (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A)),
      IsFundamentalDomain (AdelicGroupPoints.rationalSubgroup F A) D (a.m.map Subtype.val) ∧
      (a.m.map Subtype.val) D = 1 ∧
      HasProd (fun p => sliceMass a.dm p a.K / gaugeUnitMass d p)
        (((a.m.map Subtype.val) a.K).toReal * unitBallCovolume F ^ d)

/-- The single rectangle test suffices for arbitrary equal-dimensional levels. -/
def SimplyConnectedGaugeRatioReductionStatement : Prop :=
  SimplyConnectedTamagawaOneStatement.{u} → SimplyConnectedGaugeRatioStatement.{u}

end Langlands.Stabilization.TwistedElliptic
