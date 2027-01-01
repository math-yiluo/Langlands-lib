import Langlands.Stabilization.TwistedElliptic.InnerLocalDescent

/-! # A common scalar for the transport tests of an admissible stabilizer -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

theorem innerTransportDensity : InnerTransportDensityStatement.{u} := by
  intro F _ _ G _ θ L D q M R P _ Y x hx m di hm hdi
  obtain ⟨b⟩ := Enlargement.Inner.LocalChartsAt.normalization (fun p => Y.localChartsAt p hx)
  exact b.limits m di

end Langlands.Stabilization.TwistedElliptic
