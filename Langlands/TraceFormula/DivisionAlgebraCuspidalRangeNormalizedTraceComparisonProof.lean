import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction
import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonReduction
import Langlands.TraceFormula.DivisionAlgebraBoxVolumeComparison
import Langlands.TraceFormula.DivisionAlgebraTwoPlaceAwayCharts
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonProof
import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularity

/-!
# The trace comparison with a cuspidal factor at a division place, with its constant fixed by
volumes: proof

The comparison of the traces on the full canonical quotients of `GL_n` and of the unit group of
a central division algebra, for locally matching restricted tensor products with a cuspidal
factor at the first division place and regular elliptic support at the second, with the
constant fixed by the Haar volumes of corresponding product sets, follows from the simple trace
comparison for tensors with matching rational orbital terms and from the regularity of
restricted product tests on the unit group.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Polynomial
open scoped CategoryTheory.MonObj TensorProduct NNReal ENNReal Classical

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis.OperatorIdeals
open Langlands.CentralSimple
open Langlands.Automorphic.GroupSchemeFunctions GlobalizationTensor
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange
open FiniteAlgebraUnits.PlaceChart (placeChart)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ}

local notation "P" => Langlands.Global.FinitePlace F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

attribute [local instance] cuspidalProductReductionIsAffine
attribute [local instance] cuspidalProductReductionFiniteType
attribute [local instance] cuspidalProductReductionValuativeRel
attribute [local instance] cuspidalProductReductionLocalField
attribute [local instance] cuspidalProductReductionMatrixMeasurable
attribute [local instance] cuspidalProductReductionMatrixBorel
attribute [local instance] cuspidalProductReductionMatrixT2
attribute [local instance] cuspidalProductReductionMatrixLocallyCompact
attribute [local instance] cuspidalProductReductionMatrixSecondCountable
variable {p₁ p₂ : Langlands.Global.FinitePlace F}
  {Δ₁ : Type} [DivisionRing Δ₁] [Algebra (FiniteCompletion F p₁) Δ₁]
  [FiniteDimensional (FiniteCompletion F p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion F p₁) Δ₁]
  [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion F p₁) Δ₁] [IsTopologicalRing Δ₁]
  {Δ₂ : Type} [DivisionRing Δ₂] [Algebra (FiniteCompletion F p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion F p₂) Δ₂] [Algebra.IsCentral (FiniteCompletion F p₂) Δ₂]
  [TopologicalSpace Δ₂] [IsModuleTopology (FiniteCompletion F p₂) Δ₂] [IsTopologicalRing Δ₂]

attribute [local instance] cuspidalProductReductionUnitsMeasurable₁
attribute [local instance] cuspidalProductReductionUnitsBorel₁
attribute [local instance] cuspidalProductReductionUnitsMeasurable₂
attribute [local instance] cuspidalProductReductionUnitsBorel₂
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- The trace comparison with a cuspidal factor at the first division place, for a division
algebra with chosen charts whose levels at every finite place other than the two division places
are the preimages of the integral subgroups. The constant is the inverse of the scale of
`exists_productOrbitalScale`; it satisfies the volume identity for corresponding product sets. -/
theorem cuspidalRangeNormalizedTraceComparison_of_integralCharts
    (hT : DivisionAlgebraCuspidalSimpleTraceComparisonStatement)
    (hReg : DivisionAlgebraRestrictedTestRegularityStatement)
    (hdim : Module.finrank F A = n ^ 2) (hPD : ParabolicDynamicStatement.{0})
    (hD : IsConnectedReductive D) (hG : IsConnectedReductive G) (hne : p₁ ≠ p₂)
    (t₁ : FiniteCompletion F p₁ ⊗[F] A ≃ₐ[FiniteCompletion F p₁] Δ₁)
    (t₂ : FiniteCompletion F p₂ ⊗[F] A ≃ₐ[FiniteCompletion F p₂] Δ₂)
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F p₁))) [m₁.IsHaarMeasure]
    (m₁' : Measure Δ₁ˣ) [m₁'.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F p₂))) [m₂.IsHaarMeasure]
    (m₂' : Measure Δ₂ˣ) [m₂'.IsHaarMeasure]
    (C : DivisionAlgebraAwayCharts A n p₁ p₂) (hex : C.exceptional ⊆ {p₁, p₂})
    (hlev : ∀ (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
      x ∈ C.levels (.inr p) ↔
        finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p) :
    ∃ c : ℝ, 0 < c ∧
      (∀ (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
          (W : Set (InfiniteAdelicGroupPoints F G))
          (V₁ : Set (GeneralLinear n (FiniteCompletion F p₁)))
          (V₂ : Set (GeneralLinear n (FiniteCompletion F p₂)))
          (V'₁ : Set Δ₁ˣ) (V'₂ : Set Δ₂ˣ),
        MeasurableSet W → μinf W ≠ 0 → μinf W ≠ ⊤ →
        MeasurableSet V₁ → m₁ V₁ ≠ 0 → m₁ V₁ ≠ ⊤ →
        MeasurableSet V₂ → m₂ V₂ ≠ 0 → m₂ V₂ ≠ ⊤ →
        MeasurableSet V'₁ → m₁' V'₁ ≠ 0 → m₁' V'₁ ≠ ⊤ →
        MeasurableSet V'₂ → m₂' V'₂ ≠ 0 → m₂' V'₂ ≠ ⊤ →
        ENNReal.ofReal c *
            (Measure.haar : Measure (AdelicGroupPoints F G))
              {y | AdelicGroupPoints.infinite F G y ∈ W ∧
                localGLEquiv F n (.inr p₁) (atPlace F G (.inr p₁) y) ∈ V₁ ∧
                localGLEquiv F n (.inr p₂) (atPlace F G (.inr p₂) y) ∈ V₂ ∧
                ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F G (.inr p) y ∈ glIntegralSubgroup F n p} *
            m₁' V'₁ * m₂' V'₂ =
          (Measure.haar : Measure (AdelicGroupPoints F D))
              {y | (GeneralLinearGroupPoints.infiniteEquiv F n).symm
                    (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
                      (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D y))) ∈ W ∧
                Units.mapEquiv t₁.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv F A p₁ (atPlace F D (.inr p₁) y)) ∈ V'₁ ∧
                Units.mapEquiv t₂.toRingEquiv.toMulEquiv
                    (finiteAlgebraPlaceUnitEquiv F A p₂ (atPlace F D (.inr p₂) y)) ∈ V'₂ ∧
                ∀ p : P, p ≠ p₁ → p ≠ p₂ → atPlace F D (.inr p) y ∈ C.levels (.inr p)} *
            m₁ V₁ * m₂ V₂) ∧
      ∀ S : Finset (Langlands.Global.FinitePlace F), p₁ ∈ S → p₂ ∈ S →
      ∀ (fInf : ArchimedeanGL.SmoothCompactKernel F n)
        (floc : ∀ p : Langlands.Global.FinitePlace F,
          SchwartzBruhat (GeneralLinear n (FiniteCompletion F p)))
        (f'₁ : SchwartzBruhat Δ₁ˣ) (f'₂ : SchwartzBruhat Δ₂ˣ),
        HasVanishingConstantTerms (floc p₁ : GeneralLinear n (FiniteCompletion F p₁) → ℂ) →
        IsEllipticSupported (floc p₂ : GeneralLinear n (FiniteCompletion F p₂) → ℂ) →
        IsDivisionRegularSupported (FiniteCompletion F p₂) Δ₂ (f'₂ : Δ₂ˣ → ℂ) →
        AreMatching m₁ m₁' (floc p₁ : GeneralLinear n (FiniteCompletion F p₁) → ℂ)
          (f'₁ : Δ₁ˣ → ℂ) →
        AreMatching m₂ m₂' (floc p₂ : GeneralLinear n (FiniteCompletion F p₂) → ℂ)
          (f'₂ : Δ₂ˣ → ℂ) →
      ∀ (φ' : ∀ p : Langlands.Global.FinitePlace F, PlaceGroupPoints F D (.inr p) → ℂ),
        (∀ x : PlaceGroupPoints F D (.inr p₁), φ' p₁ x =
          f'₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₁ x))) →
        (∀ x : PlaceGroupPoints F D (.inr p₂), φ' p₂ x =
          f'₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p₂ x))) →
        (∀ p ∈ S, ∀ (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (x : PlaceGroupPoints F D (.inr p)),
          φ' p x = floc p (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
            (finiteAlgebraPlaceUnitEquiv F A p x))) →
      ∀ (f : AdelicGroupPoints F G → ℂ) (f' : AdelicGroupPoints F D → ℂ),
        IsAdelicInfiniteFactorization F G S
          (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteEquiv F n x))
          (fun p x => floc p (localGLEquiv F n (.inr p) x))
          (fun p => glIntegralSubgroup F n p) f →
        IsAdelicInfiniteFactorization F D S
          (fun x => fInf.1.1 (Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
            (finiteAlgebraInfiniteUnitEquiv F A x)))
          φ' (fun p => C.levels (.inr p)) f' →
        IsAdelicTestFunction F G f ∧ IsAdelicTestFunction F D f' ∧
        ∃ (hf' : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F D)))
          (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))),
          IsTraceClass (canonicalIntegratedAction F D hD f' hf') ∧
          IsTraceClass (canonicalIntegratedAction F G hG f hf) ∧
          (operatorTrace (canonicalIntegratedAction F D hD f' hf') =
            (c : ℂ) * operatorTrace (canonicalIntegratedAction F G hG f hf)) ∧
          ∀ x, canonicalIntegratedAction F G hG f hf x ∈
            canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG := by
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      classical
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | h
        · exfalso
          have hpos : 0 < Module.finrank F A := Module.finrank_pos
          rw [hdim, h0] at hpos
          exact absurd hpos (by norm_num)
        · exact h
      have hdiv : ∀ a : A, a ≠ 0 → IsUnit a := fun a ha => IsUnit.mk0 a ha
      have hcpt : CompactSpace (LeftQuotient (rationalNormOneSubgroup F D)) :=
        (Langlands.Global.divisionAlgebraUnitsCompactQuotient F A hdiv hD).1
      obtain ⟨k, hk0, ⟨κ, c₂, hκ, -, hkdef, ⟨μJ, μJ', hJ, hJ', hmG, hmD, hΦ⟩, hlc₂⟩, hk⟩ :=
        exists_productOrbitalScale C hn hD hG hdiv hne hcpt t₁ t₂ m₁ m₁' m₂ m₂'
      with_reducible
        refine ⟨(k : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hk0)), ?_, ?_⟩
      · intro μinf _ W V₁ V₂ V'₁ V'₂ hW _ _ hV₁ _ _ hV₂ _ _ hV'₁ _ _ hV'₂ _ _
        subst hkdef
        exact C.haar_box_eq_of_scales hlev hn hD hG hdiv hne t₁ t₂ m₁ m₁' m₂ m₂' κ c₂ hκ μJ μJ'
          hmG hmD hΦ hlc₂ W V₁ V₂ V'₁ V'₂ hW hV₁ hV₂ hV'₁ hV'₂
      intro S hp₁ hp₂ fInf floc f'₁ f'₂ hvan hell hreg hm₁ hm₂ φ' hφ₁ hφ₂ hφ f f' hf hf'
      have hS : C.exceptional ⊆ S := fun p hp => by
        rcases Finset.mem_insert.mp (hex hp) with h | h
        · exact h ▸ hp₁
        · exact (Finset.mem_singleton.mp h) ▸ hp₂
      have hfT : f = fun g => adelicTestTensor F n fInf (finiteTest F n S floc)
          (GeneralLinearGroupPoints.adelicHomeomorph F n g) :=
        eq_adelicTestTensor_of_factorization F n S fInf floc f hf
      have hDtest : IsAdelicTestFunction F D f' :=
        hReg F A n C.infinite C.levels C.integral C.eventually_mem C.open_compact S fInf φ'
          (chartedFactors_locallyConstant C t₁ t₂ S floc f'₁ f'₂ φ' hφ₁ hφ₂ hφ) f' hf'
      have hcC : (((k : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hk0)
      subst hfT
      have hcompare := simpleTraceComparison_singleTensor hT hdim hD hG fInf
        (finiteTest F n S floc) p₁ p₂
        (fun p q hpq hp hq => finiteTest_twoBlock_vanishing F n S floc p₁ hp₁ hvan p q hpq hp hq)
        (fun g hg => isRegularElliptic_of_mem_tsupport_productTest F n S fInf floc p₂ hp₂ hell g hg)
        (fun x => ((k : ℝ) : ℂ) * f' x) (isAdelicTestFunction_const_mul F D hDtest _)
      have hInseparable := canonicalNormOneAverage_eq_zero_of_inseparable p₂ t₂ hD S hp₂ _ φ' _ f' hf'
        (f'₂ : Δ₂ˣ → ℂ) hφ₂ hreg
      have hAvgScaled := canonicalNormOneAverage_const_mul D hD ((k : ℝ) : ℂ) f'
      have hMatching := hk S hS (fun x => fInf.1.1 x)
        (fun p => (floc p : GeneralLinear n (FiniteCompletion F p) → ℂ))
        (f'₁ : Δ₁ˣ → ℂ) (f'₂ : Δ₂ˣ → ℂ) hm₁ hm₂ φ' hφ₁ hφ₂ hφ _ f' hf hf'
      dsimp only at hMatching
      obtain ⟨hf'c, hfs, htc', htc, htr⟩ := hcompare
        (by
          intro r' hr x
          with_reducible
            exact (congrFun hAvgScaled (x⁻¹ * rationalNormOne F D r' * x)).trans
              ((congrArg (((k : ℝ) : ℂ) * ·) (hInseparable r' hr x)).trans (mul_zero _)))
        (by
          intro r r' hcorr μC hRightC hFinC hPosC μD hRightD hFinD hPosD
            νC νR νD νRD hνC hνR hνD hνRD hmass
          with_reducible
            exact @hMatching r r' hcorr μC hRightC hFinC hPosC μD hRightD hFinD hPosD
              νC νR νD νRD hνC hνR hνD hνRD hmass)
        (by
          intro r hre hno μC hRightC hFinC hPosC νC hν
          have hVanishing := canonicalOrbitalIntegral_eq_zero_of_no_division_parameter hG S _
            (fun p => (floc p : GeneralLinear n (FiniteCompletion F p) → ℂ)) _ hf r hdim hre hno
            hp₁ hp₂ t₁ t₂ C.finite C.infinite m₁ m₂ hm₁.1 hm₂.1
          with_reducible
            exact @hVanishing μC hRightC hFinC hPosC νC hν)
      have hf'int : Integrable f' (Measure.haar : Measure (AdelicGroupPoints F D)) :=
        (hf'c.const_mul (((k : ℝ) : ℂ))⁻¹).congr (Filter.Eventually.of_forall fun x => by
          change (((k : ℝ) : ℂ))⁻¹ * (((k : ℝ) : ℂ) * f' x) = f' x
          rw [← mul_assoc, inv_mul_cancel₀ hcC, one_mul])
      have hActionScaled := canonicalIntegratedAction_const_mul F D hD ((k : ℝ) : ℂ) f' hf'int hf'c
      have hR' := ((congrArg ((((k : ℝ) : ℂ))⁻¹ • ·) hActionScaled).trans
        (inv_smul_smul₀ hcC _)).symm
      have hSupport := canonicalIntegratedAction_mem_cuspidal_productTest F n S fInf floc
        hPD hG p₁ hp₁ hvan hfs
      with_reducible
        refine ⟨isAdelicTestFunction_adelicTestTensor F n fInf (finiteTest F n S floc), hDtest,
          hf'int, hfs, (congrArg IsTraceClass hR').mpr (isTraceClass_smul _ _ htc'), htc, ?_,
          hSupport⟩
      have hTrace := (congrArg operatorTrace hR').trans ((operatorTrace_smul _ _ htc').trans
        (congrArg ((((k : ℝ) : ℂ))⁻¹ * ·) htr))
      simpa only [Complex.ofReal_inv] using hTrace


set_option synthInstance.maxHeartbeats 400000 in
/-- The trace comparison with a cuspidal factor at a division place, with its constant fixed by
volumes, follows from the simple trace comparison for tensors and the regularity of restricted
product tests. -/
theorem divisionAlgebraCuspidalRangeNormalizedTraceComparison_of_prerequisites
    (hT : DivisionAlgebraCuspidalSimpleTraceComparisonStatement)
    (hReg : DivisionAlgebraRestrictedTestRegularityStatement) :
    DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement := by
  intro E _ _ A _ _ _ _ n hdim hPD hD hG p₁ p₂ hne Δ₁ _ _ _ _ _ _ t₁ Δ₂ _ _ _ _ _ _ t₂
    μ₁ _ μ'₁ _ μ₂ _ μ'₂ _ hs hsInf
  have : IsTopologicalRing Δ₁ := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₁) Δ₁
  have : IsTopologicalRing Δ₂ := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₂) Δ₂
  let : DivisionRing A := divisionRing_of_divisionChart t₁
  have : IsSimpleRing A := inferInstance
  obtain ⟨C⟩ := nonempty_divisionAlgebraAwayCharts A n p₁ p₂ hs hsInf
  obtain ⟨c, hc, hbox, h⟩ := cuspidalRangeNormalizedTraceComparison_of_integralCharts hT hReg
    hdim hPD hD hG hne t₁ t₂ μ₁ μ'₁ μ₂ μ'₂ C.twoPlace (Finset.Subset.refl _)
    C.mem_integralLevels_iff
  exact ⟨C.twoPlace.finite, C.twoPlace.infinite, C.twoPlace.levels, c, hc, C.twoPlace.integral,
    C.twoPlace.eventually_mem, C.twoPlace.open_compact,
    fun p h₁ h₂ => C.integralLevels_finite p h₁ h₂, hbox, h⟩

/-- The trace comparison with a cuspidal factor at a division place, with its constant fixed by
the Haar volumes of corresponding product sets. -/
theorem divisionAlgebraCuspidalRangeNormalizedTraceComparison :
    DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement :=
  divisionAlgebraCuspidalRangeNormalizedTraceComparison_of_prerequisites
    divisionAlgebraCuspidalSimpleTraceComparison divisionAlgebraRestrictedTestRegularity

end Langlands.TraceFormula
