import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTermsIndependence
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.RealizedStandardTermsProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroActionProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroIndependenceProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferSquareProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Normalized

/-! # Selected traces for two parabolics of a common Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean

universe u v uA uH uL

set_option maxHeartbeats 1600000 in
/-- Both geometries admit realizations. For arbitrary realizations, changing the
parabolic preserves trace class, selected traces and the finite proper remainder. -/
theorem realizedStandardTermsIndependence :
    RealizedStandardTermsIndependenceStatement.{u,v,uA,uH,uL} := by
  intro F _ _ G _ _ _ D θ χ ξ κ levi C J
  have realized : ∀ {l : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) θ}
      (X : StandardTermsGeometry D θ χ ξ l), Nonempty X.RealizationData := by
    intro l X
    obtain ⟨hc, B, E, T, hT, I, hI, h⟩ := realizedStandardTerms X
    -- The assembled return map is I for every measure, point and selection.
    exact ⟨⟨hc, B, E, T, hT, I, hI, fun i => (h 0 1 (fun _ => ∅) i).1⟩⟩
  refine ⟨realized C, realized J.geometry, ?_⟩
  intro R R' m a V _ _ _ H _ I _ L _ _ _ _ _ j ν K GV c τ test htest P P' htr
  have compareTrace : ∀ i f, IsTraceClass (P'.compression test htest i f) ∧
      operatorTrace (P'.compression test htest i f) = operatorTrace (P.compression test htest i f) := by
    intro i
    obtain ⟨A, hA, _⟩ := (standardAtZero _ _ (J.compatibleP i.1)).2
    obtain ⟨B, hB, _⟩ := (standardAtZero _ _ (J.compatibleQ i)).2
    have htransport := transferSquare F G _ _ _ _ θ i.2.rep a (C.transport i) (J.transport i)
      (J.compatibleP i.1) (J.compatibleQ i) _ _ χ ξ (C.trivial_ω i.1) (J.trivial_ω i.1)
      C.rational_ω C.continuous_ω C.continuous_ξ C.trivial_ξ (C.central i)
      (R.B i.1) (R.E i) (R'.B i.1) (R'.E i) (R.T a i) (R'.T a i)
      (R.realizes a i) (R'.realizes a i) A B hA hB
    have hcocycle := (standardAtZeroIndependence _ _ _ _
      (C.transport i).compatible (J.transport i).compatible
      (J.compatibleP i.1) (J.compatibleQ i) (R.I i) (R'.I i) A B
      (R.standard i) (R'.standard i) hA hB).1
    have hAξ := (standardAtZeroAction _ _ (J.compatibleP i.1) _ _
      (R.B i.1).right (R'.B i.1).right A hA).2 ξ
    intro f
    exact weightedTrace_independent_selected I m
      (P.ρP i.1) (P.norm_ρP i.1) (P.measurable i.1)
      (P'.ρP i.1) (P'.norm_ρP i.1) (P'.measurable i.1)
      (R.T a i) (R.I i) (R'.T a i) (R'.I i) A hAξ B htransport hcocycle
      j ν K GV c (test f) (htest f) (htr i f)
  refine ⟨fun i f => (compareTrace i f).1, fun i f => (compareTrace i f).2, ?_⟩
  intro _ hR f
  -- Changing UP preserves the regular classes and their coefficients by definition.
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun t : ℂ => ((levi i.1).coefficient i.2.val : ℂ) * t) (compareTrace i f).2

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
