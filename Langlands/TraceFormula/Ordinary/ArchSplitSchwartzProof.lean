import Langlands.TraceFormula.Ordinary.ArchSplitSchwartz

/-! # Split central Schwartz comparison -/

namespace Langlands.TraceFormula.Ordinary.Arch

universe u v

theorem splitSchwartz : SplitSchwartzStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR ζ hζ d
  exact ⟨Split.restrictSchwartz R hR ζ d hζ, Split.restrictSchwartz_apply R hR ζ hζ d,
    Split.restrictSchwartz_symm_apply R hR ζ hζ d⟩

end Langlands.TraceFormula.Ordinary.Arch
