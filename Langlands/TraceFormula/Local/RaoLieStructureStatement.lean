import Langlands.Endoscopy.Weighted.RationalLie
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.InvariantForm

/-! # Lie algebra inputs for the unipotent density -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy.Weighted
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

universe u

/-- Simultaneous invariance of a pairing and Jacobson–Morozov for
representation-nilpotent Lie elements of a connected reductive group. -/
def RaoLieStructureStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom],
    IsConnectedReductive G →
    (∃ β : LinearMap.BilinForm F (RationalLie.Space G), β.IsSymm ∧ β.Nondegenerate ∧
      β.lieInvariant (RationalLie.Space G) ∧
      ∀ (g : rationalPoints G) (a b : RationalLie.Space G), β (g • a) (g • b) = β a b) ∧
    ∀ X : RationalLie.Space G,
      (∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)), IsNilpotent (ρ.kernelDifferential F X)) →
      X = 0 ∨ ∃ H Y : RationalLie.Space G, IsSl2Triple H X Y

end Langlands.TraceFormula.Local
