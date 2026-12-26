import Langlands.Stabilization.TwistedElliptic.AdelicCosets

/-! # Adelic cosets through a connected central enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer

universe u

/-- In every connected central enlargement, adelic points of the homogeneous space are the
Galois-fixed geometric adelic cosets of the connected model. -/
def AdelicComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)
    (P : AdelicPair R), P.Comparison

end Langlands.Stabilization.TwistedElliptic
