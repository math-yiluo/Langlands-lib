import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementReduction
import Langlands.Stabilization.TwistedElliptic.StableModelResolution
import Langlands.Stabilization.TwistedElliptic.CentralEnlargement

/-! # Proof of the reduction of the connected enlargement of IV.2 -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

theorem connectedEnlargementReduction : ConnectedEnlargementReductionStatement.{u} := by
  intro hD hR hT hL hC hQ hG F _ _ G θ L D q hq
  obtain ⟨A, rfl, hA⟩ := hq
  have hss : L.SemiSpecial A.point := hA.1
  refine ⟨hD L A.point hss, fun M =>
    ⟨M.torusResolution_nonempty hR hT hL hC hQ hss.1, fun R => ?_⟩⟩
  exact enlargement_nonempty M R (M.identityComponent_reductive hR hss.1) (hG M).1 (hG M).2

end Langlands.Stabilization.TwistedElliptic
