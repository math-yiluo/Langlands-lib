import Langlands.Endoscopy.SimultaneousTransfer.Source

/-! # Reductivity of the neutral centralizer of a twisted semisimple point -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy.SimultaneousTransfer

universe u

/-- The identity component of a semisimple model for a twist of finite
geometric outer order is connected reductive in characteristic zero. -/
def TwistedCentralizerReductiveStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}, IsConnectedReductive G →
    ∀ {θ : G ≅ G}, FiniteGeometricOuterOrder θ →
    ∀ {s : rationalPoints G} (A : SemisimpleModel θ s),
      IsClosedSubgroup (identityComponentι A.Z ≫ A.i) ∧
      IsConnectedReductive (identityComponent A.Z)

end Langlands.TraceFormula.Local
