import Langlands.Stabilization.TwistedElliptic.EllipticToralCentralizer
import Langlands.Stabilization.TwistedElliptic.EllipticTorusTransportProof

/-! # Choosing a torus with central rational cocharacters in its centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

theorem ellipticToralCentralizer : EllipticToralCentralizerStatement.{u} := by
  intro F _ _ L q M D C d π h hM
  obtain ⟨S, s, hs, han⟩ := numberFieldAnisotropicMaximalTorus F C
    h.isSimplyConnectedCover.isSimplyConnected
  exact ⟨S, s, hs, M.central_of_commuting_anisotropic hM h hs han⟩

end Langlands.Stabilization.TwistedElliptic
