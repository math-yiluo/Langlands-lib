import Langlands.TraceFormula.GeometricKernel.Classes

/-! # Existence and uniqueness of the rational quasi-semisimple part -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

/-- Every rational point `d` of a connected reductive group over a field of characteristic
zero has a unique rational `s` with `IsSemisimplePart θ d s`, for every automorphism `θ`. -/
def SemisimplePartStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → ∀ (θ : G ≅ G) (d : rationalPoints G),
      ∃! s, IsSemisimplePart θ d s

end Langlands.TraceFormula.GeometricKernel
