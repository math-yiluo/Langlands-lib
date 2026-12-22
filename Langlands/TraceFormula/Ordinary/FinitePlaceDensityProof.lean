import Langlands.TraceFormula.Ordinary.FinitePlaceInclusion

/-! # Proof of `FinitePlaceDensityStatement` -/

namespace Langlands.TraceFormula.Ordinary

universe u

open FinitePlaceInclusion in
/-- The bi-level refinement and the continuous dense inclusion `H(G, ζ) → C(G, ζ)` at a finite
place, for every choice of weights on `G ⧸ Z`. -/
theorem finitePlaceDensity : FinitePlaceDensityStatement.{u} := by
  intro G _ _ _ _ _ _ Z _ _ hZ ζ W
  exact ⟨fun f U => exists_isBiInvariant_le hZ f U, finiteHecke_denseInclusion W hZ⟩

end Langlands.TraceFormula.Ordinary
