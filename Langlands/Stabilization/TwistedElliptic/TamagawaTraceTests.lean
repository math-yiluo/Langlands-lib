import Langlands.Stabilization.TwistedElliptic.SimplyConnectedTamagawaOne
import Langlands.GroupScheme.Rational.QuasiSplitInnerForm
import Langlands.GroupScheme.Rational.NumberFieldHassePrincipleStatement
import Mathlib.Topology.UnitInterval

/-! # Local estimates and simple trace tests for the absolute volume -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  {d : ℕ}

/-- The local mass with the closed additive unit ball given mass one. -/
def GaugeLevel.localFactor (a : GaugeLevel A d) (p : Place F) : ℝ :=
  sliceMass a.dm p a.K / gaugeUnitMass d p

/-- The adelic Haar measure has the scale of the convergent product divided by the
additive covolume. No value of the rational covolume is imposed. -/
def GaugeLevel.ProductNormalized (a : GaugeLevel A d) : Prop :=
  HasProd a.localFactor (((a.m.map Subtype.val) a.K).toReal * unitBallCovolume F ^ d)

/-- The polynomials used to test individual points of a bounded real spectrum. -/
def tracePeak (b : unitInterval) (n : ℕ) (x : unitInterval) : ℝ :=
  (1 - ((x : ℝ) - b) ^ 2) ^ n

/-- Diagonal of the automorphic kernel with the identity summand removed. -/
def traceRemainder (f : AdelicGroupPoints F A → ℝ) (x : AdelicGroupPoints F A) : ℝ :=
  (∑' g : rationalSubgroup F A, f (x⁻¹ * g.val * x)) - f 1

/-- A real test family with a diffuse identity term and an absolutely summable
pure point expansion of its integrated diagonal. -/
def GaugeLevel.HasTraceTests (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A))
    (law : Measure unitInterval) (f : unitInterval → ℕ → AdelicGroupPoints F A → ℝ) : Prop :=
  IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val) ∧
  ∃ (c : ℕ → ℝ) (s : ℕ → unitInterval), Summable c ∧ ∀ b n,
    Continuous (f b n) ∧ HasCompactSupport (f b n) ∧
    (∀ x : AdelicGroupPoints F A, Summable fun g : rationalSubgroup F A =>
      f b n (x⁻¹ * g.val * x)) ∧
    IntegrableOn (traceRemainder (f b n)) D (a.m.map Subtype.val) ∧
    f b n 1 = (∫ x, tracePeak b n x ∂law) ∧
    (∫ x in D, (traceRemainder (f b n) x + f b n 1) ∂(a.m.map Subtype.val)) =
      ∑' i, c i * tracePeak b n (s i)

end TraceDensity

/-- A uniform second-order error at the good places of a semisimple group. -/
def SemisimpleGaugeEstimateStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d), IsSemisimple A → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ v : FinitePlace F in cofinite,
        |a.localFactor (.inr v) - 1| ≤ C * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))

/-- The quasi-split absolute computation, for a product-normalized measure. -/
def QuasiSplitGaugeVolumeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d), IsSimplyConnected A → IsQuasiSplit A →
      a.ProductNormalized → a.t = 1

/-- Simple trace tests for a non-quasi-split group and a quasi-split inner form,
with matching integrated nonidentity contributions. The lower-dimensional volume
hypothesis is available for the comparison of proper centralizers. -/
def KottwitzGaugeTraceTestsStatement : Prop :=
  NumberFieldHassePrincipleStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d), IsSimplyConnected A → ¬ IsQuasiSplit A →
    a.ProductNormalized →
    (∀ {B : GroupScheme (Spec (CommRingCat.of F))} {j : ℕ} (b : GaugeLevel B j),
      j < d → IsSimplyConnected B → b.ProductNormalized → b.t = 1) →
    ∀ (Q : QuasiSplitInnerForm A) {e : ℕ} (a₀ : GaugeLevel Q.model e),
    a₀.ProductNormalized →
    ∃ (law : Measure unitInterval) (_ : IsProbabilityMeasure law) (_ : NullSingletonClass law)
      (D : Set (AdelicGroupPoints F A)) (D₀ : Set (AdelicGroupPoints F Q.model))
      (f : unitInterval → ℕ → AdelicGroupPoints F A → ℝ)
      (f₀ : unitInterval → ℕ → AdelicGroupPoints F Q.model → ℝ),
      a.HasTraceTests D law f ∧ a₀.HasTraceTests D₀ law f₀ ∧ ∀ b n,
        (∫ x in D, traceRemainder (f b n) x ∂(a.m.map Subtype.val)) =
          ∫ x in D₀, traceRemainder (f₀ b n) x ∂(a₀.m.map Subtype.val)

/-- Absolute volumes from good-place estimates, the quasi-split calculation and
simple trace tests. -/
def TamagawaTraceReductionStatement : Prop :=
  SemisimpleGaugeEstimateStatement.{u} → QuasiSplitGaugeVolumeStatement.{u} →
    KottwitzGaugeTraceTestsStatement.{u} → SimplyConnectedTamagawaOneStatement.{u}

end Langlands.Stabilization.TwistedElliptic
