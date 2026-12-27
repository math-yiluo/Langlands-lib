import Langlands.TraceFormula.Local.EquisingularJLawsStatement

/-! # The ordinary orbital measure criterion for weighted equisingular integrals -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- All the equisingular analytic laws are equivalent to finiteness of ordinary
orbital mass over compact sets, for arbitrary twisted points with Jordan data. -/
def EquisingularJConvergenceStatement : Prop :=
  EquisingularJLawsStatement.{u,v,w} ↔
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      {G : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
      (_ : IsConnectedReductive G) {θ : G ≅ G} (_ : FiniteGeometricOuterOrder θ)
      {s : rationalPoints G} (A : SemisimpleModel θ s) {z : rationalPoints G}
      (_ : z ∈ neutralPoints A.i) (_ : IsUnipotentRational z)
      {p : rationalPoints G} (_ : p = z * s) (C : PointCentralizer θ p)
      {dg : Measure (rationalPoints G)} [dg.IsHaarMeasure]
      (m : OrbitMeasure dg (neutralPoints C.i)) (S : Set (rationalPoints G)),
      IsCompact S → m.ν (cosetOrbit (rationalTwist θ) p
        (schemeCentralizer G θ p C.Z C.i C.represents).2.1 ⁻¹' S) ≠ ⊤

end Langlands.TraceFormula.Local
