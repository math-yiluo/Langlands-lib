import Langlands.Stabilization.TwistedElliptic.GeometricCharacter
import Langlands.Cohomology.Tate.FreeTensorCupStatement

/-! # Tate conditions for the normalized global fundamental classes -/

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open ClassFieldTheory.Global

universe u

/-- For every finite Galois extension `E/F` of number fields, the normalized global
fundamental class `fundamentalClasses F E` in `H²(Gal(E/F), C_E)` satisfies Tate's
conditions on every subgroup of `Gal(E/F)`. -/
def FundamentalTateStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [Fintype (E ≃ₐ[F] E)],
    Tate.IsTateClass (relativeIdeleClassRepresentation F E) (fundamentalClasses.{u} F E)

end Langlands.Stabilization.TwistedElliptic.Adelic
