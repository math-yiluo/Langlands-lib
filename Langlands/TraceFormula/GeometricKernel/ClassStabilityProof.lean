import Langlands.TraceFormula.GeometricKernel.ClassStabilityReduction
import Langlands.TraceFormula.GeometricKernel.RadicalSemisimpleProof

/-! # Stability of coarse classes along the rational unipotent radical: proof

`classStability` proves `Adelic.ClassStabilityStatement` by combining the reduction
`classStability_of_radicalSemisimpleConjugacy` with the proof
`radicalSemisimpleConjugacy` of `RadicalSemisimpleConjugacyStatement`. -/

namespace Langlands.TraceFormula.GeometricKernel.Adelic

/-- The class of a rational twisted parabolic point is unchanged by right
multiplication by the twist of a rational point of the radical. -/
theorem classStability : ClassStabilityStatement :=
  classStability_of_radicalSemisimpleConjugacy radicalSemisimpleConjugacy

end Langlands.TraceFormula.GeometricKernel.Adelic
