import Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaStatement
import Langlands.Automorphic.GroupSchemeCompactQuotientL2TraceClassProof
import Langlands.TraceFormula.PositiveQuotientTraceComparisonProof
import Langlands.TraceFormula.CompactRationalTraceGeometry
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Langlands.TraceFormula.AbstractTwistedKernelDiagonalTraceProof
import Langlands.TraceFormula.TwistedGeometricSide
import Langlands.TraceFormula.QuotientRightRegular
import Langlands.Analysis.HilbertSumTraceProof

/-! # The trace formula on a compact actual adelic quotient -/

noncomputable section

universe u

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

/-- The compact adelic quotient trace formula for convolution tests, with the finite
geometric expansion and the absolutely convergent Hilbert sum expansion. -/
theorem groupSchemeCompactQuotientTraceFormula :
    GroupSchemeCompactQuotientTraceFormulaStatement.{u} := by
  intro F _ _ G _ _ T i hi _ I _ e hc _ hcompact μG μQ ρ f₁ f₂ f fOne
  obtain ⟨hf, htc⟩ := groupSchemeCompactQuotientL2TraceClass F G T i hi I e hc hcompact f₁ f₂
  let Rf := haarQuotientL2IntegratedAction F G T i hi I e hc μG f hf
  refine ⟨hf, htc, ?_, ?_⟩
  · let H := normOneSubgroup F G
    let Γ := rationalNormOneSubgroup F G
    let μH : Measure H := Measure.haar
    let ν := normOneRationalQuotientHaarMeasure F G
    let : CompactSpace (PositiveRationalQuotient F G T i) := hcompact
    let : CompactSpace (LeftQuotient Γ) :=
      (positiveQuotientHomeomorph F G T i hi I e hc).symm.compactSpace
    let : DiscreteTopology Γ := rationalNormOneSubgroup_discreteTopology F G
    have hν := normOneRationalQuotientHaarMeasure_isCompatible F G
    let π := quotientRightRegular Γ ν hν.right_invariant
    let hπnorm := norm_quotientRightRegular_apply Γ ν hν.right_invariant
    let hπmeas := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μH
    have hπ := quotientRightRegular_coeFn Γ ν hν.right_invariant
    let fc : C_c(AdelicGroupPoints F G, ℂ) :=
      ⟨⟨f, continuous_convolution_compactlySupported μG f₁ f₂⟩,
        hasCompactSupport_convolution_compactlySupported μG f₁ f₂⟩
    obtain ⟨hcont, hsupp, hcompare⟩ := positiveQuotientTraceComparison F G T i hi I e hc fc
    let fOneC : C_c(H, ℂ) := ⟨⟨fOne, hcont⟩, hsupp⟩
    have hfOne : Integrable fOneC μH :=
      fOneC.continuous.integrable_of_hasCompactSupport fOneC.hasCompactSupport
    obtain ⟨hclass, htrace⟩ := hcompare hf hfOne π hπnorm hπmeas hπ
    let θ := ContinuousMulEquiv.refl H
    have hθΓ (x : H) : θ x ∈ Γ ↔ x ∈ Γ := Iff.rfl
    have hθid : (⇑(quotientAutomorphism Γ θ hθΓ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
      funext q
      induction q using Quotient.inductionOn with
      | _ x => rfl
    have hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν := by
      rw [hθid]
      exact MeasurePreserving.id ν
    have htwist : twistOperator Γ θ hθΓ ν hθν = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
      refine ContinuousLinearMap.ext fun v => Lp.ext
        ((twistOperator_coeFn Γ θ hθΓ ν hθν v).trans (Filter.Eventually.of_forall fun q => ?_))
      rw [hθid]
      rfl
    have hdiag := (integrable_twistedKernelDiagonal_and_operatorTrace_eq μH Γ ν hν θ hθΓ hθν
      π hπnorm hπmeas hπ fOneC (by
        rw [htwist, ContinuousLinearMap.comp_id]
        exact hclass.mp htc)).2
    rw [htwist, ContinuousLinearMap.comp_id] at hdiag
    obtain ⟨m, r, hr, _, hcover⟩ :=
      exists_finite_rationalOrbitRepresentatives Γ fOneC fOneC.hasCompactSupport
    refine ⟨m, r, hr, fun q hq hqtest => hcover ⟨q, hq⟩ hqtest, ?_⟩
    intro _ _ _ _ μC _ _ _ νC νΓC hνC hνΓC
    have hvol (j : Fin m) : νΓC j Set.univ ≠ ⊤ := by
      let := compactSpace_rationalCentralizer_of_compact Γ (r j)
      let : (νΓC j).Regular := (hνΓC j).regular
      exact (isCompact_univ.measure_lt_top («μ» := νΓC j)).ne
    have hsupport := exists_isCompact_twistedSupport_of_compactSpace Γ
      Subgroup.isClosed_of_discreteTopology (MonoidHom.id H) fOneC
    obtain ⟨hsum, hint⟩ := hasSum_twistedOrbitalIntegral_of_isCompatible μH Γ ν hν
      (MonoidHom.id H) continuous_id (fun _ hx => hx) fOneC hsupport r hr hcover μC νC νΓC
      hνC hνΓC hvol
    exact ⟨hvol, hint, (htrace htc).trans (hdiag.trans (hsum.unique (hasSum_fintype _)))⟩
  · intro A _ _ hA
    let W (P : A) := (P : Submodule ℂ (Lp ℂ 2 μQ))
    obtain ⟨hsum, htrace⟩ := hilbertSum_trace_hasSum W hA Rf htc
    exact ⟨fun P => isTraceClass_compression (W P) Rf htc, hsum, htrace⟩

end Langlands.TraceFormula
