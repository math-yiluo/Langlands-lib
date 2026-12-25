import Langlands.TraceFormula.GeometricKernel.FixedExpansion
import Langlands.TraceFormula.Ordinary.TruncationConstruction

/-! # Common ordinary and twisted polynomial geometric expansions -/

namespace Langlands.TraceFormula.GeometricKernel

open TwistedParabolic Ordinary.Truncation

/-- The ordinary and twisted integrated geometric expansions use a single
minimal pair, maximal compact and Weyl origin. -/
theorem polynomial : PolynomialStatement := by
  intro F _ _ G _ _ _ hG T i _ hi ν hν θ hθ _
  obtain ⟨⟨b⟩, htrans⟩ := based F G hG T i hi ν hν θ hθ
  let D := Data.ofGeneric hG hi hν
  refine ⟨b, D.reflections, D.K, D.maximalCompact, D.iwasawa, D.restriction,
    D.origin, D.origin_eq, htrans b, D.ordinaryExpansion, ?_⟩
  intro ω hω hΓ hZ
  exact D.hasExpansion b hθ (htrans b) hω hΓ hZ

end Langlands.TraceFormula.GeometricKernel
