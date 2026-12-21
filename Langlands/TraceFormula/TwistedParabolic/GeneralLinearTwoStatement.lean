import Langlands.TraceFormula.TwistedParabolic.SingleRoot
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.GroupScheme.Rational.GeneralLinearProof
import Langlands.GroupScheme.Rational.GeneralLinearIndexing

/-! # Twisted standard parabolics, signs and cutoffs on split GL₂ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme GroupScheme.RealTorusSpace

/-- Split `GL₂` with the diagonal torus and the upper triangular minimal parabolic: the single
simple root table, and the minimal standard parabolic consists, on every test scheme, of the
points whose matrix has vanishing lower left entry. -/
def GeneralLinearTwoStatement : Prop :=
  ∀ (F : Type u) [Field F],
    SingleRootTable (isConnectedReductive_generalLinear F (Fin 2))
      (GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin 2) F)
      (Aubert.General.RationalPointFamily.GL.upperCocharacter F 2)
      (GeneralLinear.simpleRootCharacter F (N := 2) 0) ∧
    ∀ (S : Over (Spec (CommRingCat.of F)))
      (x : S ⟶ (GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)).X),
      x ∈ (standardParabolic (GeneralLinear.diagonalTorus (Fin 2) (CommRingCat.of F))
        (Aubert.General.RationalPointFamily.GL.upperCocharacter F 2) ∅).carrier S ↔
        (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) S x).val 1 0 = 0

end Langlands.TraceFormula.TwistedParabolic
