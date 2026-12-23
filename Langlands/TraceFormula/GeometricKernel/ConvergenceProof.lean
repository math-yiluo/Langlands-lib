import Langlands.TraceFormula.GeometricKernel.FixedConvergenceProof
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.Global.ArthurSiegelSetsProof

/-! # Absolute convergence on a rational twisted space -/

universe v

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global ArthurParabolicSpaces ArthurTruncation TwistedParabolic

/-- Choose the height and Siegel data before specializing the geometric bound
to a compact support set in the left chart of the rational twisted space. -/
theorem absoluteConvergence : AbsoluteConvergenceStatement.{v} := by
  intro F _ _ G _ _ _ hG T i _ hi ν hν X B hθ _
  obtain ⟨⟨b⟩, htrans⟩ := based F G hG T i hi ν hν B.theta hθ
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG T i hi
  have hρ := bijective_restrictToTorus_empty parabolicSpacesComparison F G hG T i hi ν hν
  obtain ⟨K, hK, hmax, -, hSiegel⟩ := arthurSiegelSets F G T i ν hG hi hν
  obtain ⟨⟨C, T₁, hC, hcover⟩, -, -, hpart, -⟩ := hSiegel D hρ
  refine ⟨b, D, K, hK, hρ, htrans b, hmax, fun Ω hΩ => ?_⟩
  obtain ⟨c, S, hS⟩ := fixedConvergence F G hG T i hi ν hν D B.theta hθ b (htrans b)
    K hK hρ C T₁ hC hcover hpart Ω hΩ
  refine ⟨c, ↑S, S.finite_toSet, ?_⟩
  intro ω hω hΓ hZ f hf hsupp p hp
  obtain ⟨hdiag, hzero, hsum, habs, hint, -⟩ := hS ω hω hΓ hZ f hf hsupp p hp
  refine ⟨?_, hzero, hsum, habs, hint⟩
  intro s hs
  obtain ⟨hmeas, hpull, hintg, -⟩ := hdiag s hs
  exact ⟨hmeas, hpull, hintg⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
