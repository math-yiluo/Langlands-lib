import Langlands.Stabilization.TwistedElliptic.CentralAmbientGeometry
import Langlands.Stabilization.TwistedElliptic.CentralClassSquare

/-! # Computing the ambient class order via the kernel and cocenter -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The two quotient presentations of the preimage torus compute the same order. -/
theorem centralAmbientPair : CentralAmbientPairStatement.{u} := by
  intro F _ _ D B H K Q k π i q hK h hB hi hD hQ hq _ _ R
  obtain ⟨V,j,s,p,v,hV,hj,hp,hs,hv,hsp,hjv⟩ :=
    CentralAmbientGeometry.diagram R hK h hB hi hD hQ hq
  have he := CentralClassSquare.card j s p v hK R.maxTsc.1 hV R.maxT.1 hQ hj hp hs hv
  rw [hsp,hjv] at he
  exact he

end Langlands.Stabilization.TwistedElliptic
