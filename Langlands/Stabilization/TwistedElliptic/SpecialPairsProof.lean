import Langlands.Stabilization.TwistedElliptic.SpecialPairsReduction
import Langlands.Stabilization.TwistedElliptic.SpecialEllipticProof
import Langlands.Stabilization.TwistedElliptic.SpecialPairsFunctorialityProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.SpecialCompatibilityReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.SpecialRelatedReductionProof
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.SpecialFactorGeometryReduction
import Langlands.Stabilization.TwistedElliptic.SpecialFactorGeometryProof
import Langlands.Stabilization.TwistedElliptic.InnerCanonicalReduction
import Langlands.Stabilization.TwistedElliptic.InnerAlignmentProof
import Langlands.Stabilization.TwistedElliptic.InnerCorrectionProof
import Langlands.Stabilization.TwistedElliptic.InducedTransportProof
import Langlands.Stabilization.TwistedElliptic.InnerHomotopyProof
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.InnerContinuityProof

/-! # Functoriality for comparisons of special points -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Canonical transport along identifications of special points is functorial,
preserves ellipticity, and respects both inner and special classes. -/
theorem specialPairs : SpecialPairsStatement.{u} := by
  have canonical : InnerCanonicalStatement.{u} :=
    innerCanonicalReduction innerAlignment innerCorrection TorusResolution.inducedTransport
      innerHomotopy TorusResolution.inducedBijective innerContinuity
  have identifies : SpecialIdentifiesStatement.{u} := specialPairsFunctoriality.1 specialCentre
  have comparison : SpecialCanonicalStatement.{u} := specialPairsFunctoriality.2.1 canonical
  have compose : SpecialComposeStatement.{u} := specialPairsFunctoriality.2.2 identifies comparison
  have ambient : SpecialAmbientStatement.{u} := specialCompatibilityReduction.1 innerLaws
  have related : SpecialRelatedStatement.{u} := specialRelatedReduction specialSpaceStatement
    (specialFactorGeometryReduction specialFactorGeometry)
  intro F _ _ G hG
  exact specialPairsReduction identifies comparison compose specialElliptic
    (specialCompatibilityReduction.2 ambient related) hG

end Langlands.Stabilization.TwistedElliptic
