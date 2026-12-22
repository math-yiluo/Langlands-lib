import Langlands.TraceFormula.Ordinary.ArchTruncation

/-! # Compact density for the central-character Schwartz space -/

namespace Langlands.TraceFormula.Ordinary

universe u v w t

theorem archCompactDensity : ArchCompactDensityStatement.{u,v,w,t} := by
  intro A _ _ _ _ _ G _ _ _ R Z ζ hZ _ B _ _ _ _ _ Q _ _ _ π S d hc ho hs hk
  exact ⟨archCompactInclusion R ζ d hZ hc hk, archCompactInclusion_apply R ζ d hZ hc hk,
    archCompactInclusion_injective R ζ d hZ hc hk,
    Arch.denseRange_archCompactInclusion R d ζ hZ hc hk ho hs⟩

end Langlands.TraceFormula.Ordinary
