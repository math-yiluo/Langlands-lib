import Langlands.Stabilization.TwistedElliptic.SpecialPairsSteps
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps
import Langlands.Stabilization.TwistedElliptic.InnerComparison

/-! # Functoriality from the centre calculation and inner comparisons -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The three algebraic steps of special point comparison, separating
composition of canonical comparisons from their existence. -/
def SpecialPairsFunctorialityStatement : Prop :=
  (SpecialCentreStatement.{u} → SpecialIdentifiesStatement.{u}) ∧
  (InnerCanonicalStatement.{u} → SpecialCanonicalStatement.{u}) ∧
  (SpecialIdentifiesStatement.{u} → SpecialCanonicalStatement.{u} → SpecialComposeStatement.{u})

end Langlands.Stabilization.TwistedElliptic
