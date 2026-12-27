import Langlands.TraceFormula.Local.EquisingularJDescentStatement
import Langlands.Endoscopy.Weighted.RaoDomain
import Langlands.Endoscopy.Weighted.LocalExponential

/-! # Twisted orbital finiteness with an adapted grading in the semisimple centralizer -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
open scoped Endoscopy.Weighted.RationalLie

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

/-- An adapted cocharacter and invariant form in a model of the neutral
semisimple centralizer suffice for ordinary twisted orbital finiteness. -/
def EquisingularJRaoStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (_ : IsConnectedReductive G) {θ : G ≅ G} (_ : FiniteGeometricOuterOrder θ)
    {s : rationalPoints G} (A : SemisimpleModel θ s) {z : rationalPoints G}
    (_ : IsUnipotentRational z) (C : PointCentralizer θ (z * s))
    {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
    (m : OrbitMeasure dg (neutralPoints C.i))
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    (_ : IsConnectedReductive J) (j : J ⟶ G) (_ : IsClosedSubgroup j)
    (_ : (rationalPoints.map j).range = neutralPoints A.i)
    (z₀ : rationalPoints J) (_ : rationalPoints.map j z₀ = z)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ J)
    (X : RationalLie.Space J) (β : LinearMap.BilinForm F (RationalLie.Space J)),
    β.IsSymm → β.Nondegenerate → β.lieInvariant (RationalLie.Space J) →
    (∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ a b, β (q • a) (q • b) = β a b) →
    ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
      (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) → IsLieExponential J X z₀ →
    ∀ S : Set (rationalPoints G), IsCompact S →
      m.ν (cosetOrbit (rationalTwist θ) (z * s)
        (schemeCentralizer G θ (z * s) C.Z C.i C.represents).2.1 ⁻¹' S) ≠ ⊤

end Langlands.TraceFormula.Local
