import Langlands.TraceFormula.Local.EquisingularJ

/-! # Discriminant factorization near a twisted semisimple point -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Near the identity in the full centralizer, the varying part of the
discriminant is exactly the discriminant in the connected centralizer. -/
def ArthurDiscriminantStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ →
    ∀ (s : rationalPoints G) (S : SemisimpleModel θ s),
    ∀ᶠ x in 𝓝 (1 : rationalPoints G), x ∈ (rationalTwist θ).centralizer s →
      ∃ z : rationalPoints (identityComponent S.Z),
        rationalPoints.map (identityComponentι S.Z ≫ S.i) z = x ∧
        sqrtDiscriminant θ (x * s) =
          sqrtDiscriminant (Iso.refl (identityComponent S.Z)) z * sqrtDiscriminant θ s

end Langlands.TraceFormula.Local
