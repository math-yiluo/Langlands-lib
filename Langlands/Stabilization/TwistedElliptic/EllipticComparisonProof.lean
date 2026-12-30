import Langlands.Stabilization.TwistedElliptic.EllipticIndexInputs
import Langlands.Stabilization.TwistedElliptic.EllipticResolutionProof
import Langlands.Stabilization.TwistedElliptic.PreservedTorusConjugacyProof
import Langlands.Stabilization.TwistedElliptic.ResolutionFixedDiagram

/-! # Labesse IV.1.3 for the elliptic index in torus coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

/-- Elliptic points admit resolutions with equal degree-one cokernel orders. -/
theorem ellipticComparison : EllipticComparisonStatement.{u} := by
  intro F _ _ G hG θ p q hp hq _ _
  obtain ⟨R,ha,hp',hf,han⟩ := ellipticResolution hG θ p hp
  obtain ⟨S,ha',hq',hf',han'⟩ := ellipticResolution hG θ q hq
  obtain ⟨g,b,hc,ht⟩ := preservedTorusConjugacy hG θ p q R.maxT S.maxT hp' hq'
  have hR : R.HasFixedData (adjointAt θ p) := ⟨hp',hf,han⟩
  have hS : S.HasFixedData (adjointAt θ q) := ⟨hq',hf',han'⟩
  exact ⟨R,S,resolutionConjugacy hR hS ha ha' g b hc ht⟩

end Langlands.Stabilization.TwistedElliptic
