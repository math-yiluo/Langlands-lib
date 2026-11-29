import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction
import Langlands.Analysis.OperatorTraceProof
import Langlands.Automorphic.GroupSchemeCompactQuotientL2TraceClassProof
import Langlands.Global.AdelicDixmierMalliavin
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.TraceFormula.CompactRationalTraceGeometry
import Langlands.TraceFormula.PositiveQuotientTraceComparisonProof
import Langlands.TraceFormula.AbstractTwistedKernelDiagonalTraceProof
import Langlands.TraceFormula.TwistedGeometricSide
import Langlands.TraceFormula.QuotientRightRegular

/-! # The geometric trace expansion on a compact canonical automorphic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration

namespace Langlands.TraceFormula

private theorem positiveTraceClass_of_compact
    (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
    (hcomp : CompactSpace (PositiveRationalQuotient F G T i))
    (f : AdelicGroupPoints F G → ℂ) (hf : IsAdelicTestFunction F G f)
    (hfI : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    IsTraceClass (haarQuotientL2IntegratedAction F G T i hi I e hc Measure.haar f hfI) := by
  let μG : Measure (AdelicGroupPoints F G) := Measure.haar
  let π := haarQuotientL2BoundedRightAction F G T i hi I e hc
  let hn := norm_haarQuotientL2BoundedRightAction F G T i hi I e hc
  let hm := haarQuotientL2Orbit_aestronglyMeasurable F G T i hi I e hc μG
  obtain ⟨m, φ, ψ, -, hsum⟩ := hf.exists_eq_sum_convolution hG
  let w (j : Fin m) : AdelicGroupPoints F G → ℂ :=
    fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂μG
  have hconv := groupSchemeCompactQuotientL2TraceClass F G T i hi I e hc hcomp
  obtain ⟨hI, ht⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum μG π hn hm
    Finset.univ w fun j _ => hconv (φ j) (ψ j)
  have heq : f = ∑ j : Fin m, w j := by
    funext g
    simpa only [Finset.sum_apply] using hsum g
  change IsTraceClass (integratedIsometricAction μG π hn hm f hfI)
  rwa [integratedIsometricAction_congr μG π hn hm heq hfI hI]

set_option maxHeartbeats 2200000 in
/-- A smooth compactly supported test on a compact canonical automorphic quotient
has a trace-class action and the finite centralizer-weighted expansion. -/
theorem canonicalCompactTraceExpansion
    (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (hcomp : CompactSpace (NormOneRationalQuotient F G))
    (f : AdelicGroupPoints F G → ℂ) (hf : IsAdelicTestFunction F G f)
    (hfI : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    IsTraceClass (canonicalIntegratedAction F G hG f hfI) ∧
    let H := normOneSubgroup F G
    let Γ := rationalNormOneSubgroup F G
    let fOne := canonicalNormOneAverage F G hG f
    ∃ (m : ℕ) (r : Fin m → Γ),
      (∀ j k, IsTwistedConjugate Γ (MonoidHom.id H) (r j : H) (r k : H) → j = k) ∧
      (∀ j, ∃ x : H, fOne (x⁻¹ * (r j : H) * x) ≠ 0) ∧
      (∀ q : Γ, (∃ x : H, fOne (x⁻¹ * (q : H) * x) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id H) (r j : H) (q : H)) ∧
      SimpleTraceGeometricExpansion Γ (MonoidHom.id H) (Measure.haar : Measure H) fOne
        (operatorTrace (canonicalIntegratedAction F G hG f hfI)) r := by
  let H := normOneSubgroup F G
  let Γ := rationalNormOneSubgroup F G
  let μH : Measure H := Measure.haar
  let ν := normOneRationalQuotientHaarMeasure F G
  let : CompactSpace (LeftQuotient Γ) := hcomp
  let : μH.IsMulRightInvariant :=
    normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let : DiscreteTopology Γ := rationalNormOneSubgroup_discreteTopology F G
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  have hs := isSplitComponent_canonicalComponent F G
  have hj := isSplitComponent_canonicalRestrictionComponent F G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let fC : C_c(AdelicGroupPoints F G, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
  let U := splitComponentL2Equiv F G hj hs
  let B := haarQuotientL2IntegratedAction F G T i hi I e hs.1.2 Measure.haar f hfI
  let A := canonicalIntegratedAction F G hG f hfI
  have hcompP : CompactSpace (PositiveRationalQuotient F G T i) :=
    (positiveQuotientHomeomorph F G T i hi I e hs.1.2).compactSpace
  have htB : IsTraceClass B := positiveTraceClass_of_compact F G hG T i hi I e hs.1.2
    hcompP f hf hfI
  have hU (v) : U (B v) = A (U v) :=
    splitComponentL2Equiv_integratedAction F G hi hj hs Measure.haar f hfI I e v
  let C := U.toLinearIsometry.toContinuousLinearMap
  let D := U.symm.toLinearIsometry.toContinuousLinearMap
  have hB : (C.comp B).comp D = A := by
    apply ContinuousLinearMap.ext
    intro v
    change U (B (U.symm v)) = A v
    rw [hU, U.apply_symm_apply]
  have hDC : B.comp (D.comp C) = B := by
    apply ContinuousLinearMap.ext
    intro v
    change B (U.symm (U v)) = B v
    rw [U.symm_apply_apply]
  obtain ⟨htA, -, htraceB⟩ := operatorTraceCyclicity _ _ B C D htB
  rw [hB] at htA
  rw [hB, hDC] at htraceB
  have hν := normOneRationalQuotientHaarMeasure_isCompatible F G
  let π := quotientRightRegular Γ ν hν.right_invariant
  let hπnorm := norm_quotientRightRegular_apply Γ ν hν.right_invariant
  let hπmeas := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μH
  have hπ := quotientRightRegular_coeFn Γ ν hν.right_invariant
  let fOne := canonicalNormOneAverage F G hG f
  have heqOne : fOne = fun x : H =>
      ∫ a, fC (positivePointMap F G T i a * x) ∂normalizedPositiveHaarMeasure F G T i hi I e hs.1.2 := by
    funext x
    unfold fOne canonicalNormOneAverage
    rw [intrinsicPositiveHaarMeasure_eq F G T i hi I e hs.1.2 hs.1.1.1]
    rfl
  have hp := positiveQuotientTraceComparison F G T i hi I e hs.1.2 fC
  rw [← heqOne] at hp
  let fOneC : C_c(H, ℂ) := ⟨⟨fOne, hp.1⟩, hp.2.1⟩
  have hOneI : Integrable fOneC μH :=
    fOneC.continuous.integrable_of_hasCompactSupport fOneC.hasCompactSupport
  let ROne := integratedIsometricAction μH π hπnorm hπmeas fOneC hOneI
  obtain ⟨hT, hTr⟩ := hp.2.2 hfI hOneI π hπnorm hπmeas hπ
  have hTC : IsTraceClass ROne := hT.mp htB
  have htrOne : operatorTrace A = operatorTrace ROne := htraceB.trans (hTr htB)
  let θ : H ≃ₜ* H := ContinuousMulEquiv.refl H
  have hθΓ (x : H) : θ x ∈ Γ ↔ x ∈ Γ := Iff.rfl
  have hθid : (⇑(quotientAutomorphism Γ θ hθΓ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν := by
    rw [hθid]
    exact MeasurePreserving.id _
  have htwist : twistOperator Γ θ hθΓ ν hθν = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun v => Lp.ext
      ((twistOperator_coeFn Γ θ hθΓ ν hθν v).trans (Filter.Eventually.of_forall fun q => ?_))
    rw [hθid]
    rfl
  have hdiag := integrable_twistedKernelDiagonal_and_operatorTrace_eq μH Γ ν hν θ hθΓ hθν
    π hπnorm hπmeas hπ fOneC (by
      rw [htwist, ContinuousLinearMap.comp_id]
      exact hTC)
  rw [htwist, ContinuousLinearMap.comp_id] at hdiag
  have hsupp := exists_isCompact_twistedSupport_of_compactSpace Γ
    Subgroup.isClosed_of_discreteTopology (MonoidHom.id H) fOneC
  obtain ⟨m, r, hr, hrnz, hcov⟩ := exists_finite_rationalOrbitRepresentatives Γ fOneC
    fOneC.hasCompactSupport
  refine ⟨htA, m, r, hr, hrnz, hcov, ?_⟩
  intro mC bC mD bD μC iR iF iP νC νD hνC hνD
  have hfin (j : Fin m) : νD j Set.univ ≠ ⊤ := by
    let : CompactSpace (LeftQuotient
        (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) (r j : H)))) :=
      compactSpace_rationalCentralizer_of_compact Γ (r j)
    let : (νD j).Regular := (hνD j).regular
    exact (isCompact_univ.measure_lt_top («μ» := νD j)).ne
  obtain ⟨hsum, hint⟩ := hasSum_twistedOrbitalIntegral_of_isCompatible μH Γ ν hν
    (MonoidHom.id H) continuous_id (fun _ h => h) fOneC hsupp r hr hcov μC νC νD hνC hνD hfin
  exact ⟨hfin, hint, htrOne.trans (hdiag.2.trans (hsum.unique (hasSum_fintype _)))⟩

end Langlands.TraceFormula
