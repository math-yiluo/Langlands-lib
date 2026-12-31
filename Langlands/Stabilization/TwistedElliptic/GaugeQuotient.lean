import Langlands.Stabilization.TwistedElliptic.RationalGaugeLevels
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReduction

/-! # Quotient integration and finite products of gauge measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

/-- The integral of a function over the source equals the integral over the target
of its average on the fibres, extended by zero off the adelic image. -/
def QuotientIntegrates {F : Type u} [Field F] [NumberField F]
    {K B H : GroupScheme (Spec (CommRingCat.of F))} (i : K ⟶ B) (π : B ⟶ H)
    (dk : AdelicMeasure K) (db : AdelicMeasure B) (dh : AdelicMeasure H) : Prop :=
  ∀ (f : AdelicGroupPoints F B → ℝ≥0∞) (g : AdelicGroupPoints F H → ℝ≥0∞),
    Measurable f → Measurable g →
    ((∀ h, h ∉ Set.range (AdelicGroupPoints.map F B H π) → g h = 0) ∧
     ∀ b, g (AdelicGroupPoints.map F B H π b) =
       ∫⁻ t, f (AdelicGroupPoints.map F K B i t * b) ∂dk) →
    (∫⁻ h, g h ∂dh) = ∫⁻ b, f b ∂db

/-- In a cocenter sequence with simply connected derived group, use strip
covolume one on the kernel and the connected normalization on the other groups. -/
def CocenterIntegrationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {D B H : GroupScheme (Spec (CommRingCat.of F))} (i : D ⟶ B) (π : B ⟶ H),
    IsDerivedSubgroup i → IsSimplyConnected D → IsTorus H →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π →
    ∀ (dd : AdelicMeasure D) (db : AdelicMeasure B) (dh : AdelicMeasure H),
      IsCovolume dd 1 → IsConnectedTamagawa db → IsConnectedTamagawa dh →
      QuotientIntegrates i π dd db dh

/-- Logarithm of the finite gauge volume relative to a given strip covolume,
with the additive measure in each parameter space normalized on the unit ball. -/
def TraceDensity.GaugeLevel.logFactor {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ} (a : GaugeLevel A d)
    (v : ℝ) (s : Finset (Place F)) : ℝ :=
  Real.log (a.volume s) - Real.log v - ∑ p ∈ s, Real.log (gaugeBall p d 1)

/-- Additivity of the dimension and eventual additivity of logarithmic gauge
factors for a short exact sequence with compatible adelic Haar measures. -/
def GaugeQuotientStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {K B H : GroupScheme (Spec (CommRingCat.of F))} (i : K ⟶ B) (π : B ⟶ H),
    IsClosedSubgroup i → RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π →
    ∀ (dk : AdelicMeasure K) (db : AdelicMeasure B) (dh : AdelicMeasure H) (x y z : ℝ),
      IsCovolume dk x → IsCovolume db y → IsCovolume dh z →
      QuotientIntegrates i π dk db dh →
      ∀ {k b h : ℕ} (l : GaugeLevel K k) (m : GaugeLevel B b) (n : GaugeLevel H h),
        b = k + h ∧ ∀ᶠ s in atTop, m.logFactor y s = l.logFactor x s + n.logFactor z s

end Langlands.Stabilization.TwistedElliptic
