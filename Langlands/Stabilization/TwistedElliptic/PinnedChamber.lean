import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Dynamic.WeightExclusion

/-! # Detecting the pinned chamber with fixed Lie vectors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false

/-- For a pinned automorphism, containment on fixed Lie vectors detects equality of
regular dynamic parabolics when the first cocharacter is strictly dominant. -/
def PinnedChamberStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (e : p.Iso p)
    (nu psi : cocharacterLattice p.torus),
    (∀ a ∈ p.base.support, 0 < latticePairing p.torus (p.rootDatum.root a) nu) →
    IsRegularCocharacter p.inclusion psi →
    (∀ X : Additive (lieKernel G (CommRingCat.of k)),
      Lie.targetMapLinear e.groupIso.hom (CommRingCat.of k) X = X →
      X.toMul.val ∈ (Dynamic.parabolic (CommGroupScheme.groupHom nu ≫ p.inclusion)).carrier _ →
      X.toMul.val ∈ (Dynamic.parabolic (CommGroupScheme.groupHom psi ≫ p.inclusion)).carrier _) →
    Dynamic.parabolic (CommGroupScheme.groupHom nu ≫ p.inclusion) =
      Dynamic.parabolic (CommGroupScheme.groupHom psi ≫ p.inclusion)

end Langlands.Stabilization.TwistedElliptic
