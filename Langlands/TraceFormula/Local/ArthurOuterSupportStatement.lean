import Langlands.TraceFormula.Local.EquisingularJDescentStatement

/-! # Uniform compact support in the outer variable of twisted descent -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Uniform control modulo the neutral centralizer of the semisimple part
for elements near a unipotent point in its twisted centralizer. -/
def ArthurOuterSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (_ : IsConnectedReductive G) {θ : G ≅ G} (_ : FiniteGeometricOuterOrder θ)
    {s : rationalPoints G} (A : SemisimpleModel θ s) {z : rationalPoints G},
    z ∈ (rationalTwist θ).centralizer s → IsUnipotentRational z →
    ∀ S : Set (rationalPoints G), IsCompact S →
      ∃ D : Set (LeftQuotient (neutralPoints A.i)), IsCompact D ∧
        ∀ᶠ w in 𝓝 z, w ∈ (rationalTwist θ).centralizer s →
          ∀ x, (rationalTwist θ).conj x (w * s) ∈ S → leftQuotientMap _ x ∈ D

end Langlands.TraceFormula.Local
