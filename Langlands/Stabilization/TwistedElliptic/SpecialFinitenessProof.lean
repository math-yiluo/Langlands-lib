import Langlands.Stabilization.TwistedElliptic.SpecialGeometric
import Langlands.Stabilization.TwistedElliptic.SpecialFiniteness
import Langlands.Stabilization.TwistedElliptic.SpecialOrbitRefinementProof

/-! # Finiteness of stable special classes over compact support -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Combine the compactness correction, geometric separation and the finite
stable refinement inside each geometric orbit. -/
theorem specialFinitenessStatement : SpecialFinitenessStatement.{u} := by
  intro F _ _ G hG θ L D _ hr Ω hΩ
  obtain ⟨C, hC, hc⟩ := SpecialSupport.compact_representatives (D := D) hG hr Ω hΩ
  obtain ⟨T, hT, ht⟩ := SpecialSupport.geometric_finite hG D hr Ω hΩ
  choose Q hQ hq using fun p => specialOrbitRefinement hG D p C hC
  refine ⟨⋃ p ∈ T, Q p, hT.biUnion (fun p _ => hQ p), ?_⟩
  intro r M R P _ h
  obtain ⟨z, δ, hz, hd⟩ := h
  have hδ := hc P z δ hz hd
  obtain ⟨p, hp, he⟩ := ht P z δ hz hd
  obtain ⟨s, hs, hst⟩ := hq p M R P he ⟨δ, hδ, hd⟩
  exact ⟨s, Set.mem_biUnion hp hs, hst⟩

end Langlands.Stabilization.TwistedElliptic
