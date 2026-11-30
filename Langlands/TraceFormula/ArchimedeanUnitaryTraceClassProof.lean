import Langlands.Analysis.SmoothCoordinatePolynomialApproximationProof
import Langlands.TraceFormula.ArchimedeanCompactPolynomialRankProof
import Langlands.TraceFormula.ArchimedeanCompactPolynomialSmoothing

/-! # Trace class for irreducible unitary representations at the archimedean places -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.ArchimedeanGL ArchimedeanUnitary

universe uF uE

/-- Every smooth compactly supported test has trace-class integral in an
irreducible unitary representation of the mixed archimedean general linear group. -/
theorem archimedeanUnitaryTraceClass : ArchimedeanUnitaryTraceClassStatement.{uF, uE} := by
  intro F _ _ n _ _ μ _ E _ _ _ π hπ f
  have hRank := archimedeanCompactPolynomialRank.{uF, uE}
  have hPoly := Langlands.Analysis.smoothCoordinatePolynomialApproximation.{0, uF}
  let K := standardInfiniteCompact F n
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let whole : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let ν := Measure.haarMeasure whole
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure whole
  let : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have hR := hRank F n ν E π hπ
  refine ⟨integratedKernel μ π hπ.1 f, integratedKernel_isIntegratedOperator μ π hπ.1 f, ?_⟩
  apply integratedKernel_isTraceClass_of_isHilbertSchmidt μ π hπ.1 _ f
  intro g
  exact integratedKernel_isHilbertSchmidt_of_polynomialApproximation ν μ π hπ.1 hR g
    (hasRapidCompactPolynomialApproximation ν μ π hπ.1 hPoly g)

end Langlands.TraceFormula
