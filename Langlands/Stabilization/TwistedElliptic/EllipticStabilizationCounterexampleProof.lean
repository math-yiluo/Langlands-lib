import Langlands.Stabilization.TwistedElliptic.EllipticStabilizationCounterexample
import Langlands.Stabilization.TwistedElliptic.EllipticStabilizationSupportProof
import Langlands.Stabilization.TwistedElliptic.SpecialIsolation
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryGeometricProof

/-! # The unitary obstruction to simultaneous elliptic stabilization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Centralizer

universe u

set_option backward.isDefEq.respectTransparency false

/-- With trivial positive twisted centre, simultaneous stabilization forces the
geometric orbit of an elliptic, split-regular identity to meet the special locus. -/
theorem ellipticStabilization_geometricallySpecial_one (H : EllipticStabilizationStatement.{u})
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (he : IsElliptic hG θ 1) (hr : SplitRegular θ)
    [Subsingleton (positiveTwistedCentre θ)] : D.GeometricallySpecial 1 := by
  by_contra hno
  obtain ⟨U, hU, hu⟩ := SpecialSupport.isolation_one hG D he.1 hno
  obtain ⟨q, M, R, P, δ, hδ, h⟩ := ellipticStabilizationSupport_one H hG D he hr U hU
  exact hu P δ hδ h

/-- The rational unitary example precludes simultaneous elliptic stabilization. -/
theorem ellipticStabilizationCounterexample : EllipticStabilizationCounterexampleStatement := by
  intro H
  obtain ⟨G, hG, θ, L, D, e, ρ, _, hr, he, hc, hno, _⟩ := pairExpansionUnitaryGeometric
  obtain ⟨x, hx⟩ := ellipticStabilization_geometricallySpecial_one H hG D he hr
  exact hno _ hx x rfl

end Langlands.Stabilization.TwistedElliptic
