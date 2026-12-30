import Langlands.TraceFormula.Ordinary.OutsideKernelUnitary
import Langlands.TraceFormula.TwistedDiscrete.SelectionFourierCoefficient

/-! # Integrated scalar induction and its kernel trace -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm TwistedDiscrete

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (w : C(M, ℂ))
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (dk : Measure I.K) [IsFiniteMeasure dk]
  (hn : ∀ g φ, Covariant I w φ →
    ‖restrictSection I dk (rightShift g φ)‖ = ‖restrictSection I dk φ‖)
  (dg : Measure G) [IsFiniteMeasureOnCompacts dg] (f : C_c(G, ℂ))

/-- The strong integral of the induced representation against a compact test. -/
def integrated : picture I w dk →L[ℂ] picture I w dk :=
  integratedOperator dg (ρ := induced I w dk hn) (norm_induced I w dk hn)
    (fun x => (continuous_induced I w dk hn x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

theorem integrated_apply (x : picture I w dk) :
    integrated I w dk hn dg f x = ∫ g, f g • induced I w dk hn g x ∂dg :=
  integratedOperator_apply dg (ρ := induced I w dk hn) (norm_induced I w dk hn) _ _ _ x

/-- The ambient `L²` vector of the integrated section has a continuous representative. -/
theorem integrated_embed (φ : sections I w) :
    (integrated I w dk hn dg f (embedSection I w dk φ)).val =
      ContinuousMap.toLp 2 dk ℂ (∫ g, f g • orbit I φ.val g ∂dg) := by
  rw [integrated_apply]
  let V := fun g => f g • induced I w dk hn g (embedSection I w dk φ)
  let W := fun g => f g • orbit I φ.val g
  have hV : Integrable V dg :=
    (f.continuous.smul (continuous_induced_embed I w dk hn φ)).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  have hW : Integrable W dg :=
    (f.continuous.smul (continuous_orbit I φ.val)).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  let j := (picture I w dk).subtypeL
  let B : C(I.K, ℂ) →L[ℂ] Lp ℂ 2 dk := ContinuousMap.toLp 2 dk ℂ
  change j (∫ g, V g ∂dg) = B (∫ g, W g ∂dg)
  rw [← j.integral_comp_comm hV, ← B.integral_comp_comm hW]
  apply integral_congr_ae
  filter_upwards with g
  dsimp only [V, W]
  rw [map_smul, map_smul, induced_embed]
  rfl

theorem integrated_section (φ : sections I w) :
    ((integrated I w dk hn dg f (embedSection I w dk φ)).val : I.K → ℂ) =ᵐ[dk]
      fun k => ∫ g, f g * φ.val (k.val * g) ∂dg := by
  rw [integrated_embed]
  have hi : Integrable (fun g => f g • orbit I φ.val g) dg :=
    (f.continuous.smul (continuous_orbit I φ.val)).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  refine (ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ) _).trans ?_
  filter_upwards with k
  rw [ContinuousMap.integral_apply hi]
  rfl

variable [T2Space G] [LocallyCompactSpace G] [dg.IsMulLeftInvariant]
  [IsTopologicalGroup M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (dm : Measure M) (du : Measure I.U) [dm.IsHaarMeasure] [du.IsHaarMeasure]
  (hi : I.IsIwasawaMeasure dg dm (du.prod dk))

include hi in
/-- The strong integral equals the kernel compressed to the compact picture. -/
theorem integrated_eq (hw : ∀ m n, w (m * n) = w m * w n) :
    integrated I w dk hn dg f = sectionOperator I w dk f dm du := by
  apply ContinuousLinearMap.ext
  intro x
  refine (dense_embedSection I w dk).induction_on x
    (isClosed_eq (integrated I w dk hn dg f).continuous
      (sectionOperator I w dk f dm du).continuous) fun φ => ?_
  apply Subtype.ext
  apply Lp.ext
  exact (integrated_section I w dk hn dg f φ).trans
    (sectionOperator_section I w dk f dm du hw dg hi φ.val φ.property).symm

include hi in
theorem integrated_trace (hw : ∀ m n, w (m * n) = w m * w n) (hf : LeftFinite I f) :
    IsTraceClass (integrated I w dk hn dg f) ∧
      operatorTrace (integrated I w dk hn dg f) = operatorTrace (operator I f dm du dk w) := by
  rw [integrated_eq I w dk hn dg f dm du hi hw]
  exact sectionOperator_trace I w dk f dm du hw (traceClass I f dm du dk hf w)

include hi in
/-- The trace is a Levi character integral when the inducing weight factors as `δ * χ`. -/
theorem integrated_character (δ χ : C(M, ℂ)) (he : w = δ * χ)
    (hw : ∀ m n, w (m * n) = w m * w n) (hf : LeftFinite I f) :
    operatorTrace (integrated I w dk hn dg f) =
      ∫ m, descend I f du dk δ m * χ m ∂dm := by
  rw [(integrated_trace I w dk hn dg f dm du hi hw hf).2, he]
  exact trace_of_leftFinite I f dm du dk hf δ χ

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
