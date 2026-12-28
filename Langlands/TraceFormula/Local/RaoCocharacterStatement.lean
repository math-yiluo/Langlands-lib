import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.GroupScheme.Lie.CocharacterGrading
import Mathlib.Algebra.Lie.Sl2

/-! # The rational cocharacter of an sl₂-triple -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy.Weighted
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

universe u

/-- Integrate the diagonal member of a rational triple in an affine algebraic
group in characteristic zero, with the normalization coming from `1 + ε`. -/
def RaoCocharacterStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (H E F : RationalLie.Space G), IsSl2Triple H E F →
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, Lie.cocharacterLieVector χ = H

end Langlands.TraceFormula.Local
