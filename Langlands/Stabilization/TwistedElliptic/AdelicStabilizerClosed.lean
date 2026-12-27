import Langlands.Stabilization.TwistedElliptic.AdelicTransport

/-! # Closedness of the adelic stabilizers in the connected model -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- For every adelic pair attached to a torus resolution of a closed subgroup with smooth affine
source, and every geometric adelic representative `x` of the connected model, the adelic points
of the inner form `x⁻¹ A x`, that is the subgroup `AdelicPair.stab x` of the adelic points of the
enlarged group `H`, form a closed subset. With `i` the inclusion of the stable centralizer of a
quasi-semisimple twisted point, this is the first conjunct of `AdelicTransportStatement`. -/
def AdelicStabilizerClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (P : AdelicPair R) (x : P.Rep), IsClosed (P.stab x : Set (AdelicGroupPoints F P.H))

end Langlands.Stabilization.TwistedElliptic
