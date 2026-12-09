import Langlands.BaseChange.CyclicInductionAlgebraFactorScalar
import Langlands.TraceFormula.CyclicInductionAdelicDetCharacter
import Langlands.TraceFormula.CyclicInductionCompositeGoodPlaceSphericalMatching
import Langlands.BaseChange.CyclicInductionUnitMatchingFiniteLevel
import Langlands.TraceFormula.GeneralLinearDeterminantCuspidalTrace
import Langlands.TraceFormula.CyclicInductionUniformTraceFromExpansions

/-! # The uniform cyclic comparison for tests with simple expansions -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Unramified
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped CategoryTheory.MonObj CompactlySupported Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]
  (l m : ℕ) (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)

set_option hygiene false in local notation "N" => (m + 1) * l + m + 1
set_option hygiene false in local notation "G" => cyclicBaseGroup K N
set_option hygiene false in local notation "H" => cyclicBaseGroup L (m + 1)

variable
  (TH : CommGroupScheme (Spec (CommRingCat.of L))) (iH : TH.toGrp ⟶ H)
  (hiH : Function.Injective (characterRestrict iH)) [(characterRestrict iH).range.FiniteIndex]
  (IH : Type u) [Fintype IH] (eH : TH.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) IH)
  (hcH : IsCentral iH) [(Measure.haar : Measure (normOneSubgroup L H)).IsMulRightInvariant]
  (TG : CommGroupScheme (Spec (CommRingCat.of K))) (iG : TG.toGrp ⟶ G)
  (hiG : Function.Injective (characterRestrict iG)) [(characterRestrict iG).range.FiniteIndex]
  (IG : Type u) [Fintype IG] (eG : TG.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) IG)
  (hcG : IsCentral iG) [(Measure.haar : Measure (normOneSubgroup K G)).IsMulRightInvariant]
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (hNorm : χ.HasNormKernel L)
  (μG : ∀ i : Place K, Measure (GeneralLinear N (placeCompletion K i)))
  (μH : ∀ i : Place K, Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L i)))

set_option hygiene false in local notation "ω" =>
  (adelicUnitaryDeterminant K N χ hNorm.hasFiniteOrder).toMonoidHom
set_option hygiene false in local notation "hω" =>
  (adelicUnitaryDeterminant K N χ hNorm.hasFiniteOrder).continuous
set_option hygiene false in local notation "hΓ" =>
  adelicUnitaryDeterminant_trivial_positiveRational K N χ hNorm.hasFiniteOrder TG iG IG eG
set_option hygiene false in local notation "Γ" => positiveRationalSubgroup K G TG iG
set_option hygiene false in local notation "Q" => PositiveRationalQuotient K G TG iG
set_option hygiene false in local notation "μQ" => positiveRationalQuotientHaarMeasure K G TG iG
set_option hygiene false in local notation "M" =>
  (positiveQuotientCharacterMultiplier K (cyclicBaseGroup K ((m + 1) * (l + 1)))
    TG iG hiG IG eG hcG ω hΓ hω).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in local notation "Δ" => cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀
set_option hygiene false in local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)

set_option maxHeartbeats 3200000 in
/-- The unit matching and the finite spherical insertions can be realized
outside one finite level. A common positive scalar compares the trace
formula tests at every enlargement of that level. -/
def CyclicInductionCompositeGeometricComparisonAtLevelsStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  IsCyclicAlgebra σ (l + 1) →
  (∀ i, ∃ y : NumberField.RingOfIntegers L, (y : L) = b i) →
  e₀ ≠ 0 → σ e₀ = (-1) ^ ((m + 1) * ((l + 1) - 1)) * e₀ →
  (∀ i, (μG i).IsHaarMeasure ∧ (μH i).IsHaarMeasure) →
  (∀ p : Langlands.Global.FinitePlace K,
    μG (.inr p) = finiteIntegralHaar K N p ∧ μH (.inr p) = finiteWeilProductHaar K L (m + 1) p) →
  ∀ (T : Finset (Langlands.Global.FinitePlace K)) (U : Finset (Langlands.Global.FinitePlace L)),
    ∃ (s : Finset (Langlands.Global.FinitePlace K)) (c : ℝ),
      T ⊆ s ∧ U ⊆ cyclicInductionUpperLevel (E := L) s ∧ 0 < c ∧
      (∀ p ∉ s, χ.IsUnramifiedAt p ∧
        (∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) = 1) ∧
        HasCyclicInductionSphericalMatchingAt (m := m) p σ b e₀ χ hχ) ∧
      (∀ p : Langlands.Global.FinitePlace K, p ∉ s →
        ∀ (νG : Measure (GeneralLinear N (placeCompletion K (.inr p))))
          (νH : Measure (GeneralLinear (m + 1) (LocalBaseChangeAlgebra K L (.inr p)))),
          νG.IsHaarMeasure → νH.IsHaarMeasure →
          νG (glUnitSet K N (.inr p)) = 1 → νH (localUnitSet K L (m + 1) (.inr p)) = 1 →
          AreWeightedTransferMatching
            (algebraRestrictionEmbedding (localBasis K L b (.inr p)) (m + 1))
            ((ω).comp ((AdelicGroupPoints.ofPlace K G (.inr p)).comp
              (localGLEquiv K N (.inr p)).symm.toMonoidHom))
            (Δ (.inr p)) νG νH ((glUnitSet K N (.inr p)).indicator 1)
            ((localUnitSet K L (m + 1) (.inr p)).indicator 1)) ∧
      ∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
        ∀ (f : C_c(AdelicGroupPoints L H, ℂ)) (φ : C_c(AdelicGroupPoints K G, ℂ)),
          CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ω μG μH Δ
            (numberFieldLevelPlaces K s') f φ →
          CyclicInductionSimpleExpansions K L (l + 1) b (m + 1) TH iH hiH IH eH hcH
            TG iG hiG IG eG hcG f φ →
            CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH
              TG iG hiG IG eG hcG M c f φ

set_option maxHeartbeats 6500000 in
theorem cyclicInductionCompositeGeometricComparisonAtLevels :
    CyclicInductionCompositeGeometricComparisonAtLevelsStatement K L l m σ b e₀
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG χ hχ hNorm μG μH := by
  intro hFL hσ hb hNZ hSign hHaar hFinite T U
  classical
  obtain ⟨S, hTS, hUnit⟩ := cyclicInductionUnitMatchingFiniteLevel hFL K L (m + 1) (l + 1)
    (Nat.succ_pos m) b hb χ hχ hNorm σ hσ e₀ hNZ hSign (numberFieldLevelPlaces K T)
  let B := S.preimage (Sum.inr : Langlands.Global.FinitePlace K → Place K) Sum.inr_injective.injOn
  have hB (p : Langlands.Global.FinitePlace K) : p ∈ B ↔ (Sum.inr p : Place K) ∈ S :=
    Finset.mem_preimage
  obtain ⟨s, hBs, hU, hSpherical⟩ := cyclicInductionCompositeCofiniteSphericalMatching
    (m := m) σ b e₀ χ hχ hFL hσ hNorm hb hNZ hSign B U
  have hTs : T ⊆ s := fun p hp => hBs ((hB p).mpr (hTS ((finite_mem_numberFieldLevelPlaces K T p).mpr hp)))
  let ψ : Q → ℂ := fun z => (quotientUnitaryWeight Γ ω hΓ z : ℂ)
  have hM (f : Lp ℂ 2 μQ) : (M f : Q → ℂ) =ᵐ[μQ] fun z => ψ z * f z := by
    let : BorelSpace Q := positiveRationalQuotient_borelSpace K G TG iG hiG IG eG hcG
    exact quotientCharacterMultiplier_coeFn Γ ω hΓ μQ hω f
  have hCompare := cyclicInductionUniformTraceFromExpansions K L (l + 1) b (m + 1)
    TH iH hiH IH eH hcH TG iG hiG IG eG hcG ω μG μH Δ M σ χ ψ
    (numberFieldLevelPlaces K s) hσ hNorm (fun _ => rfl) hω hΓ (fun _ => rfl) hM
    (infinite_mem_numberFieldLevelPlaces K s) hHaar
    (fun p _ => ⟨by rw [(hFinite p).1]; exact finiteIntegralHaar_self K N p,
      by rw [(hFinite p).2]; exact finiteWeilProductHaar_self K L (m + 1) p⟩)
    (cyclicInductionAlgebraFactorProduct K L (l + 1) (m + 1) b χ hχ σ hσ e₀ hNZ hSign)
    (fun p => cyclicInductionPlaceFactor_infinite_square_mul b χ hχ hNorm.hasFiniteOrder σ e₀ p)
    (fun p hp => hUnit p fun h => hp ((finite_mem_numberFieldLevelPlaces K s p).mpr
      (hBs ((hB p).mpr h))))
  obtain ⟨c, hc, hCompare⟩ := hCompare
  refine ⟨s, c, hTs, hU, hc, hSpherical,
    (fun p hp => hUnit p fun h => hp (hBs ((hB p).mpr h))), fun s' hs => hCompare _ ?_⟩
  intro i hi
  cases i with
  | inl a => exact infinite_mem_numberFieldLevelPlaces K s' a
  | inr p =>
    exact (finite_mem_numberFieldLevelPlaces K s' p).mpr (hs ((finite_mem_numberFieldLevelPlaces K s p).mp hi))

end Langlands.TraceFormula
