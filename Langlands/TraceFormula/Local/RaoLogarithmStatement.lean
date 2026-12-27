import Langlands.TraceFormula.Local.EquisingularJ
import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.RationalLie

/-! # A nilpotent logarithm inside a closed subgroup -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy.Weighted

universe u

/-- Unipotence detected in the ambient group gives a logarithm in the
subgroup whose differentials in all matrix representations are nilpotent. -/
def RaoLogarithmStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (j : J ⟶ G) (_ : IsClosedSubgroup j) (z : rationalPoints J),
    IsUnipotentRational (rationalPoints.map j z) →
    ∃ X : RationalLie.Space J, IsLieExponential J X z ∧
      ∀ (n : ℕ) (ρ : MatrixRepresentation J (Fin n)), IsNilpotent (ρ.kernelDifferential F X)

end Langlands.TraceFormula.Local
