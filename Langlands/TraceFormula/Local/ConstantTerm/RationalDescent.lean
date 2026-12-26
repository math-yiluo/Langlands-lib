import Langlands.TraceFormula.Local.ConstantTerm.Parabolic
import Langlands.Endoscopy.SimultaneousTransfer.SourceRestriction

/-! # Descent of the normalized constant term on nonarchimedean rational points -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances

universe u

/-- Realization of rational Levi coordinates with the specified Haar measures.
The parabolic chart recovers the given coordinates, including the chosen product factors,
and the Haar modulus agrees with the absolute determinant on the Lie algebra. -/
def Realizes {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : LeviCoordinates α β) (P : LeviChart (rationalTwist α) (rationalTwist β))
    (dg : Measure (rationalPoints G)) (dm : Measure (rationalPoints M)) : Prop :=
  P.modulus = L.modulus ∧
  ∃ (h : IsLocallyConstant P.modulus)
    (du : Measure P.U) (_ : du.IsHaarMeasure) (dk : Measure P.K) (_ : dk.IsHaarMeasure),
    P.parabolicChart h du dk = L.chart ∧ P.IsIwasawaMeasure dg dm (du.prod dk)

/-- With the character and Haar choices of `SourceRestriction`, both families of regular
orbital integrals converge. The normalized local constant term gives one linear map on the
full orbital quotients for all parabolics and compact subgroups with the same Levi inclusions.
Its values at the common strongly regular points are the ambient normalized orbital integrals. -/
def RationalDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (D : Source α) (R : Source β),
    SourceRestriction L D R →
    ∃ (h : D.Converges) (k : R.Converges),
    ∃! T : (D.tests h).Q →ₗ[ℂ] (R.tests k).Q,
    ∀ L' : LeviCoordinates α β, L'.chart.i = L.chart.i → L'.chart.j = L.chart.j →
      SourceRestriction L' D R →
      (∃ P, Realizes L' P D.dg R.dg) ∧
      (∀ (p : L'.regular) x,
        (R.tests k).eval p.val (T x) = (D.tests h).eval (L'.ambient p) x) ∧
      ∀ P, Realizes L' P D.dg R.dg →
        ∀ f : SchwartzBruhat (rationalPoints G), ∃ g : SchwartzBruhat (rationalPoints M),
          (∀ y, g y = P.constantTerm D.dg R.dg D.ω f y) ∧
          T ((D.tests h).classOf f) = (R.tests k).classOf g

end Langlands.TraceFormula.Local.ConstantTerm
