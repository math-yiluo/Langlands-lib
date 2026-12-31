import Langlands.Stabilization.TwistedElliptic.AdelicTransportModel
import Langlands.Stabilization.TwistedElliptic.AdelicTransportSteps

/-! # Transported Haar measures with a prescribed base measure -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

theorem adelicTransportExists : AdelicTransportExistsStatement.{u} := by
  intro F _ _ I G _ _ i R P da ha
  obtain ⟨dm, hm, h⟩ := P.exists_sliceComparison
  exact P.transportsFrom_of_slices dm hm h da ha

end Langlands.Stabilization.TwistedElliptic
