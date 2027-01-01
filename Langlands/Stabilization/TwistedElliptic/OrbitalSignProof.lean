import Langlands.GroupScheme.KottwitzSignProductFormula
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalProof
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof

/-! # The global orbital sign for a twisted stable coset -/

universe u
namespace Langlands.Stabilization.TwistedElliptic

/-- The orbital sign is well defined and right invariant. At a quasi-semisimple
rational point it is one. -/
theorem orbitalSign : OrbitalSignStatement.{u} :=
  orbitalSignStatement_of_inputs Langlands.GroupScheme.kottwitzSignProductFormula neutralReductive
    Langlands.GroupScheme.quasiSplitInnerFormModelUnique adelicEndpointLocal

end Langlands.Stabilization.TwistedElliptic
