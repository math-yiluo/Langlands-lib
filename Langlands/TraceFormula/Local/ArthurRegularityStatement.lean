import Langlands.TraceFormula.Local.ArthurWeighted

/-! # Regularity of the weights and discriminant in equisingular recovery -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open Endoscopy.Weighted.LogGerm (Torus)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w

/-- The quotient weights are continuous and measurable. At an equisingular
semisimple part, the square root of the ambient discriminant is unchanged
by sufficiently small perturbations in the split centre. -/
def ArthurRegularityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {θ : G ≅ G} {τ : M ≅ M}
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a : Submodule ℝ E}
    {T : Type} [Fintype T] (X : ArthurData θ τ R a T),
    (∀ {p : rationalPoints M} (C : PointCentralizer τ p) (L : leviSpaces R a),
      Continuous (X.quotientWeight C L) ∧ Measurable (X.quotientWeight C L)) ∧
    (IsConnectedReductive M →
      ∀ {s : rationalPoints M} (S : SemisimpleModel θ (X.A.point s)),
        X.A.Equisingular S →
        ∀ᶠ t in 𝓝 (1 : Torus F T),
          sqrtDiscriminant θ (X.A.point (X.cen t * s)) = sqrtDiscriminant θ (X.A.point s))

end Langlands.TraceFormula.Local
