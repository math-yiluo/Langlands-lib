import Langlands.TraceFormula.Local.ConstantTerm.Auxiliary
import Langlands.TraceFormula.Local.ConstantTerm.Smooth

/-! # Smooth auxiliary tests and realization on central extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal PointInstances Manifold ContDiff
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z

/-- Local constancy on the central extension with support compact after projection. -/
def AuxiliaryLocallyConstantStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    {X₁ : Type v} [TopologicalSpace X₁]
    {M₁ : Type w} [Group M₁] [TopologicalSpace M₁] [IsTopologicalGroup M₁]
    {Y₁ : Type z} [TopologicalSpace Y₁]
    [LocallyCompactSpace Y₁]
    {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type w} [CommGroup Z]
    (A : AuxiliaryChart P B₁ C₁ Z) (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] (χ₀ : G →* ℂˣ), Continuous χ₀ → IsLocallyConstant P.modulus →
    ∀ f : X₁ → ℂ, IsLocallyConstant f →
    (∃ S : Set X, IsCompact S ∧ ∀ x, f x ≠ 0 → A.πX x ∈ S) →
    IsLocallyConstant (A.constantTerm dg dm χ₀ f)

/-- Smoothness in the real Lie group orbit charts upstairs. -/
def AuxiliarySmoothStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {G₁ : Type u} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [T2Space G₁] [SecondCountableTopology G₁] [LocallyCompactSpace G₁]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G₁] [IsManifold 𝓘(ℝ, E) ∞ G₁] [LieGroup 𝓘(ℝ, E) ∞ G₁]
    {X₁ : Type v} [TopologicalSpace X₁]
    {M₁ : Type w} [Group M₁] [TopologicalSpace M₁] [IsTopologicalGroup M₁]
    [T2Space M₁] [SecondCountableTopology M₁] [LocallyCompactSpace M₁]
    (E' : Type w) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' M₁] [IsManifold 𝓘(ℝ, E') ∞ M₁] [LieGroup 𝓘(ℝ, E') ∞ M₁]
    {Y₁ : Type z} [TopologicalSpace Y₁]
    [LocallyCompactSpace Y₁]
    {B₁ : TwistedSpace G₁ X₁} {C₁ : TwistedSpace M₁ Y₁} {Z : Type w} [CommGroup Z]
    (A : AuxiliaryChart P B₁ C₁ Z) (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] (χ₀ : G →* ℂˣ), Continuous χ₀ → C₁.IsTopological →
    SmoothTwist B₁ 𝓘(ℝ, E) → SmoothTwist C₁ 𝓘(ℝ, E') → ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ A.i →
    ∀ f : X₁ → ℂ, SmoothFunction B₁ 𝓘(ℝ, E) f →
    (∃ S : Set X, IsCompact S ∧ ∀ x, f x ≠ 0 → A.πX x ∈ S) →
    SmoothFunction C₁ 𝓘(ℝ, E') (A.constantTerm dg dm χ₀ f)

/-- On nonarchimedean rational points the given auxiliary extension and compatible Levi
coordinates give the required chart and a map on central-character tests for each continuous
ambient character. For the trivial character the formula is `AuxiliaryLevi.constant`. -/
def AuxiliaryRationalStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (H J M N : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType N.X.hom]
    (θ : H ≅ H) (φ : J ≅ J) (σ : M ≅ M) (ψ : N ≅ N)
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ) (L : AuxiliaryLevi E B) (S : Stable E) (T : Stable B),
    L.SameCharacter S T → L.down.chart.Iwasawa S.dg T.dg →
    ∃ (P : LeviChart (rationalTwist θ) (rationalTwist σ))
      (A : AuxiliaryChart P (rationalTwist φ) (rationalTwist ψ) (rationalPoints B.C.toGrp))
      (h : IsLocallyConstant P.modulus)
      (du : Measure P.U) (_ : du.IsHaarMeasure) (dk : Measure P.K) (_ : dk.IsHaarMeasure),
      P.parabolicChart h du dk = L.down.chart ∧ P.IsIwasawaMeasure S.dg T.dg (du.prod dk) ∧
      (∀ g, A.π g = E.project g) ∧ (∀ m, A.i m = L.up.chart.i m) ∧ A.c = B.includeCenter ∧
      A.j = L.up.chart.j ∧ A.πX = E.project ∧ A.πY = B.project ∧
      (∀ (u : P.U) (hu : u.val ∈ L.down.chart.U), A.σ u = (L.radical ⟨u.val, hu⟩).val) ∧
      (∀ (χ₀ : rationalPoints H →* ℂˣ), Continuous χ₀ →
        ∃! D : E.testSpace S.χ →ₗ[ℂ] B.testSpace T.χ, ∀ f y,
          (D f).val y = A.constantTerm S.dg T.dg χ₀ f.val y) ∧
      ∀ (f : E.testSpace S.χ) y, A.constantTerm S.dg T.dg 1 f.val y = L.constant S f y

/-- Regularity and realization for auxiliary tests. -/
def AuxiliaryTestsStatement : Prop :=
  AuxiliaryLocallyConstantStatement.{u,v,w,z} ∧ AuxiliarySmoothStatement.{u,v,w,z} ∧
    AuxiliaryRationalStatement.{u}

end Langlands.TraceFormula.Local.ConstantTerm
