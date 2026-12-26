import Langlands.TraceFormula.Local.ConstantTerm.Parabolic
import Langlands.TraceFormula.Local.ConstantTerm.Smooth
import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Langlands.Analysis.Local.HaarLine
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Haar coordinates for the normalized constant term on smooth compact tests -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy Langlands.Analysis Langlands.HaarLine
open Langlands.Stabilization.Local.WeightedReal Langlands.HarmonicAnalysis
open scoped Manifold ContDiff TensorProduct

universe u v w z

/-- The locally convex inductive limit of the finite-dimensional spaces of locally constant
functions on fixed finite compact open partitions, extended by zero. -/
@[instance_reducible] def schwartzTopology (X : Type v) [TopologicalSpace X] : TopologicalSpace (SchwartzBruhat X) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℂ) (fun p : Seminorm ℂ (SchwartzBruhat X) => p)).topology

/-- Read a map on tests tensored with Haar lines in the coordinates specified by `dg` and `dm`. -/
def inHaarCoordinates {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type z} [AddCommGroup W] [Module ℂ W]
    (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure]
    (T : V ⊗[ℂ] Mes G →ₗ[ℂ] W ⊗[ℂ] Mes M) : V →ₗ[ℂ] W :=
  (testCoord dm W).toLinearMap.comp (T.comp (testCoord dg V).symm.toLinearMap)

/-- A single map on Schwartz–Bruhat tests tensored with Haar lines gives the normalized
constant term, continuous for the locally convex test topologies, in every Haar coordinate. -/
def SchwartzMesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C),
    IsLocallyConstant P.modulus →
    ∀ (χ : G →* ℂˣ), Continuous χ →
    letI := schwartzTopology X
    letI := schwartzTopology Y
    ∃! T : SchwartzBruhat X ⊗[ℂ] Mes G →ₗ[ℂ] SchwartzBruhat Y ⊗[ℂ] Mes M,
      ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
        Continuous (inHaarCoordinates dg dm T) ∧
        ∀ f y, inHaarCoordinates dg dm T f y = P.constantTerm dg dm χ f y

/-- In fixed left orbit charts, one map on compact smooth manifold tests tensored with Haar
lines gives the normalized constant term in every Haar coordinate, continuously for the
manifold test topologies. -/
def ManifoldMesStatement : Prop :=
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
    ∀ (χ : G →* ℂˣ), Continuous χ → ∀ (x₀ : X) (y₀ : Y),
    letI := testTopology E G
    letI := testTopology E' M
    ∃! T : ManifoldTestFunction 𝓘(ℝ, E) G ⊗[ℂ] Mes G →ₗ[ℂ]
        ManifoldTestFunction 𝓘(ℝ, E') M ⊗[ℂ] Mes M,
      ∀ (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M) [dm.IsHaarMeasure],
        Continuous (inHaarCoordinates dg dm T) ∧
        ∀ f m, (inHaarCoordinates dg dm T f).val m =
          P.constantTerm dg dm χ (f.val ∘ (B.chartHomeomorph P.ambient x₀).symm) (C.left m y₀)

/-- Normalized constant terms in Haar coordinates on both kinds of compact smooth tests. -/
def TestMeasuresStatement : Prop :=
  SchwartzMesStatement.{u,v,w,z} ∧ ManifoldMesStatement.{u,v,w,z}

end Langlands.TraceFormula.Local.ConstantTerm
