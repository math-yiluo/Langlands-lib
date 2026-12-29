import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning

/-! # Descent of the positive coroot sum for a compatible pinning -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The positive coroot sum of a Galois-compatible pinning comes from a
cocharacter of its descended torus. -/
def PinnedCorootDescentStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (D : GaloisCompatiblePinningData k K G),
    ∃ μ : cocharacterLattice D.torus,
      cocharacterLattice.baseChange (algebraBaseMap k K) D.torus μ =
        cocharacterLattice.congr D.torusIso D.pinning.positiveCorootSum

end Langlands.Stabilization.TwistedElliptic
