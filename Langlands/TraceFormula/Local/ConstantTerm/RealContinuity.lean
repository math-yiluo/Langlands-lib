import Langlands.TraceFormula.Local.ConstantTerm.Smooth
import Langlands.Stabilization.Local.WeightedReal.CutoffExtension

/-! # The normalized constant term in the real test function topologies -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy Langlands.Analysis
open Langlands.Stabilization.Local.WeightedReal
open scoped Manifold ContDiff

universe u v w z

/-- In arbitrary left orbit coordinates the normalized constant term on compactly supported
smooth tests is a continuous linear map for `testTopology`. It is also continuous with values
in `almostCompactTopology` after inclusion for any smooth finite-dimensional real height. -/
def RealContinuityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (E' : Type w) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [LieGroup 𝓘(ℝ, E') ∞ M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    SmoothTwist B 𝓘(ℝ, E) → SmoothTwist C 𝓘(ℝ, E') → ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ P.i →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
      (χ : G →* ℂˣ), Continuous χ → ∀ (x₀ : X) (y₀ : Y),
    letI := testTopology E G
    letI := testTopology E' M
    ∃! T : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, E') M,
      (∀ f m, (T f).val m =
        P.constantTerm dg dm χ (f.val ∘ (B.chartHomeomorph P.ambient x₀).symm) (C.left m y₀)) ∧
      Continuous T ∧
      ∀ (n : ℕ) (H : M → Fin n → ℝ) (hH : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, Fin n → ℝ) ∞ H),
        letI := almostCompactTopology E' (Fin n → ℝ) H
        Continuous ((includeCompactTest E' (Fin n → ℝ) hH).comp T)

end Langlands.TraceFormula.Local.ConstantTerm
