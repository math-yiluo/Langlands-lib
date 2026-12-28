import Langlands.Stabilization.TwistedElliptic.NeutralReductiveStatement
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalStatement
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueStatement

/-! # Local and global hypotheses for the orbital sign formula -/

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The product formula, reductivity of the neutral twisted centralizer, uniqueness of
quasi-split models and local comparison of endpoints imply existence, invariance and
rational reciprocity of orbital signs. -/
def OrbitalSignReductionStatement : Prop :=
  KottwitzSignProductFormulaStatement.{u} →
  NeutralReductiveStatement.{u} →
  QuasiSplitInnerFormModelUniqueStatement.{u} →
  AdelicEndpointLocalStatement.{u} →
  OrbitalSignStatement.{u}

end Langlands.Stabilization.TwistedElliptic
