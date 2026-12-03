import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaStatement
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.AbstractSimpleWeightedProof
import Langlands.Analysis.Local.ScaledMeasureL2Equiv

/-!
# Proof of the simple trace formula for `GL_n` weighted by a character

The unweighted simple trace formula supplies trace class, rational representatives and
centralizer integrability. Pullback to the norm-one quotient carries the integrated action to
that of the positive-factor average and carries the multiplier to that of the restricted
character. The abstract weighted formula then evaluates the trace.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

set_option maxHeartbeats 1000000 in
/-- The simple trace formula on the adelic `GL_n` quotient with a unitary character weight. -/
theorem generalLinearSimpleWeightedTraceFormula : GeneralLinearSimpleWeightedTraceFormulaStatement.{u} := by
  classical
  intro F _ _ n hPD hG T i hi _ I _ e hc _ μG ω hω hωtriv ωQ hωQ M hM
    f₁ f₂ hHS₁ hHS₂ hrad f v hell fOne
  obtain ⟨h, htc, m, r, hpair, hrell, hcover, hmeasures⟩ :=
    generalLinearSimpleTraceFormula F n hPD hG T i hi I e hc f₁ f₂ hHS₁ hHS₂ hrad v hell
  let G₁ := normOneSubgroup F GLₙ
  let Γ := rationalNormOneSubgroup F GLₙ
  let μ₁ : Measure G₁ := Measure.haar
  let ν := normOneRationalQuotientHaarMeasure F GLₙ
  let νP := positiveRationalQuotientHaarMeasure F GLₙ T i
  let : SigmaCompactSpace G₁ := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hν : IsCompatible Γ μ₁ Measure.count ν :=
    normOneRationalQuotientHaarMeasure_isCompatible F GLₙ
  let π := quotientRightRegular Γ ν hν.right_invariant
  have hπnorm := norm_quotientRightRegular_apply Γ ν hν.right_invariant
  have hπmeas := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ₁
  have hπae := quotientRightRegular_coeFn Γ ν hν.right_invariant

  let fc : C_c(AdelicGroupPoints F GLₙ, ℂ) :=
    ⟨⟨f, continuous_convolution_compactlySupported μG f₁ f₂⟩,
      hasCompactSupport_convolution_compactlySupported μG f₁ f₂⟩
  obtain ⟨hOc, hOs, -⟩ := positiveQuotientTraceComparison F GLₙ T i hi I e hc fc
  let fOneC : C_c(G₁, ℂ) := ⟨⟨fOne, hOc⟩, hOs⟩
  let R := haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μG f h
  let R₁ := integratedIsometricAction μ₁ π hπnorm hπmeas fOneC
    (fOneC.continuous.integrable_of_hasCompactSupport fOneC.hasCompactSupport)
  have htcM : IsTraceClass (R.comp M) := isTraceClass_precomp R M htc

  let j := positiveQuotientMeasurableEquiv F GLₙ T i hi I e hc
  have hj : MeasurePreserving j ν νP := measurePreserving_positiveQuotient F GLₙ T i hi I e hc
  have hjmap : Measure.map j ν = (1 : ℝ≥0∞) • νP := by rw [one_smul, hj.map_eq]
  let U := MeasureTransport.l2Equiv j hjmap one_ne_zero ENNReal.one_ne_top
  have hU (φ : Lp ℂ 2 νP) : (U φ : LeftQuotient Γ → ℂ) =ᵐ[ν] φ ∘ j :=
    MeasureTransport.coeFn_l2Equiv j hjmap one_ne_zero ENNReal.one_ne_top φ

  let p := normOneProjection F GLₙ T i hi I e hc
  let hρ := haarQuotientMeasureRightInvariant F GLₙ T i hi I e hc
  let ρ := quotientL2RightAction F GLₙ T i νP hρ
  have hAction (g : AdelicGroupPoints F GLₙ) (φ : Lp ℂ 2 νP) :
      U (ρ g φ) = π (p g) (U φ) := by
    apply Lp.ext
    filter_upwards [hU (ρ g φ), hj.quasiMeasurePreserving.ae_eq_comp
      (coeFn_quotientL2RightTranslate F GLₙ T i νP hρ g φ),
      hπae (p g) (U φ), (hν.right_invariant (p g)).quasiMeasurePreserving.ae_eq_comp (hU φ)]
      with q hleft hpos hright hnorm
    have hq : j (rightTranslate Γ (p g) q) =
        LeftCosetSpace.rightTranslate (positiveRationalSubgroup F GLₙ T i) g (j q) := by
      obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
      exact positiveQuotientHomeomorph_rightTranslate F GLₙ T i hi I e hc g
        (LeftCosetSpace.mk Γ x)
    exact hleft.trans (hpos.trans ((congrArg (φ : _ → ℂ) hq.symm).trans
      (hnorm.symm.trans hright.symm)))

  -- The product Haar normalization gives the average appearing in the norm-one action.
  have hIntegrated (φ : Lp ℂ 2 νP) : U (R φ) = R₁ (U φ) := by
    let μA := normalizedPositiveHaarMeasure F GLₙ T i hi I e hc
    let : SigmaFinite μA := normalizedPositiveHaarMeasure_sigmaFinite F GLₙ T i hi I e hc
    let d := normOneDecomposition F GLₙ T i hi I e
    let k (g : AdelicGroupPoints F GLₙ) := f g • ρ g φ
    have hk : Integrable k μG :=
      haarQuotientL2ActionIntegrand_integrable F GLₙ T i hi I e hc μG f h φ
    have hd : MeasurePreserving d (μA.prod μ₁) μG :=
      measurePreserving_normOneDecomposition F GLₙ T i hi I e hc
    have hprod : Integrable (fun z => U (k (d z))) (μA.prod μ₁) :=
      (hd.integrable_comp_emb d.toMeasurableEquiv.measurableEmbedding).2
        (U.toContinuousLinearMap.integrable_comp hk)
    have hp (a : intrinsicSubgroup F T) (x : G₁) : p (d (a, x)) = x := by
      change p (positivePointMap F GLₙ T i a * x) = x
      rw [map_mul, normOneProjection_positivePointMap, normOneProjection_normOne, one_mul]
    have hintegrand (a : intrinsicSubgroup F T) (x : G₁) :
        U (k (d (a, x))) = f (d (a, x)) • π x (U φ) := by
      rw [show k (d (a, x)) = f (d (a, x)) • ρ (d (a, x)) φ from rfl, map_smul, hAction, hp]
    change U (∫ g, k g ∂μG) = ∫ x, fOne x • π x (U φ) ∂μ₁
    calc
      _ = ∫ g, U (k g) ∂μG := (U.toContinuousLinearMap.integral_comp_comm hk).symm
      _ = ∫ z, U (k (d z)) ∂(μA.prod μ₁) :=
        (hd.integral_comp' (f := d.toMeasurableEquiv) (fun g => U (k g))).symm
      _ = ∫ x, ∫ a, U (k (d (a, x))) ∂μA ∂μ₁ := integral_prod_symm _ hprod
      _ = _ := by simp only [hintegrand, integral_smul_const]; rfl

  let ω₁ := ω.comp G₁.subtype
  have hω₁ : Continuous ω₁ := hω.comp continuous_subtype_val
  have hΓω : ∀ delta ∈ Γ, ω₁ delta = 1 := by
    rintro delta ⟨q, rfl⟩
    exact hωtriv _ (rationalSubgroup_le_positiveRationalSubgroup F GLₙ T i ⟨q, rfl⟩)
  let ω₁Q : LeftQuotient Γ → ℂ := ωQ ∘ j
  have hω₁Q (x : G₁) : ω₁Q (Quotient.mk _ x) = (ω₁ x : ℂ) := hωQ x
  let M₁ := (U.toContinuousLinearMap.comp M).comp U.symm.toContinuousLinearMap
  have hM₁ (w : Lp ℂ 2 ν) : (M₁ w : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => ω₁Q q * w q := by
    obtain ⟨φ, rfl⟩ := U.surjective w
    have hMU : M₁ (U φ) = U (M φ) := by
      change U (M (U.symm (U φ))) = U (M φ)
      rw [U.symm_apply_apply]
    rw [hMU]
    filter_upwards [hU (M φ), hj.quasiMeasurePreserving.ae_eq_comp (hM φ), hU φ]
      with q hleft hmul hright
    exact hleft.trans (hmul.trans (congrArg (ω₁Q q * ·) hright.symm))

  have hconj :
      (U.toContinuousLinearMap.comp (R.comp M)).comp U.symm.toContinuousLinearMap =
        R₁.comp M₁ := by
    apply ContinuousLinearMap.ext
    intro w
    exact hIntegrated (M (U.symm w))
  obtain ⟨htc₁, -, htrace⟩ :=
    operatorTraceCyclicity (Lp ℂ 2 νP) (Lp ℂ 2 ν) (R.comp M)
      U.toContinuousLinearMap U.symm.toContinuousLinearMap htcM
  have hUU : U.symm.toContinuousLinearMap.comp U.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 νP) :=
    ContinuousLinearMap.ext U.symm_apply_apply
  rw [hconj] at htc₁ htrace
  rw [hUU, ContinuousLinearMap.comp_id] at htrace

  have hgeom (k : Fin m) := generalLinearNormOne_compact_closed F n v (r k) (hrell k)
  have hsupp := exists_isCompact_twistedSupport Γ (ContinuousMulEquiv.refl G₁)
    (fun k => (r k : G₁)) (fun k => (hgeom k).1) (fun k => (hgeom k).2) fOne hOs hcover
  refine ⟨h, htcM, m, r, hpair, hrell, hcover, ?_⟩
  intro mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC
  obtain ⟨hvol, hint, -⟩ := @hmeasures mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC
  refine ⟨hvol, hint, htrace.symm.trans ?_⟩
  exact @abstractSimpleWeightedTraceFormula.{u} G₁ _ _ _ _ _ _ _ _ μ₁ _ _ Γ _ _ _ ν hν
    ω₁ hω₁ hΓω ω₁Q hω₁Q M₁ hM₁ π hπnorm hπmeas hπae fOneC htc₁ hsupp m r hpair hcover
    mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC hvol hint

end Langlands.TraceFormula
