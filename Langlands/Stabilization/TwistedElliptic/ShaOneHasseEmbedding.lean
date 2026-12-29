import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel

/-! # Adelic triviality and the torsor Hasse kernel over number fields -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

/-- In any universe, adelically trivial classes for an affine group of finite type
embed into locally trivial scheme cocycle classes, with the same Galois values. -/
def ShaOneHasseEmbeddingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom], ∃ e : ShaOne G ↪ NumberFieldHasseKernel F G,
    ∀ c : ShaOne G, ∃ (ξ : Cocycle G (GaloisCocycle.cover F (AlgebraicClosure F)))
      (hξ : ξ.LocallyTrivial) (z : GaloisZ1 G),
      NumberFieldHasseKernel.mk ξ hξ = e c ∧ Quotient.mk _ z = c.val ∧
      TwistedConjugacy.schemeValues ξ = z.val

end Langlands.Stabilization.TwistedElliptic
