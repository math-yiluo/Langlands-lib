import Langlands.BaseChange.CyclicInductionAlgebraFactorScalar
import Langlands.TraceFormula.CyclicInductionAdelicDetCharacter
import Langlands.TraceFormula.CyclicInductionGoodPlaceSphericalMatching
import Langlands.TraceFormula.CyclicInductionSphericalUnitMatching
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
  [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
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
  (positiveQuotientCharacterMultiplier K G TG iG hiG IG eG hcG ω hΓ hω).toContinuousLinearEquiv.toContinuousLinearMap
set_option hygiene false in local notation "Δ" => cyclicInductionPlaceFactor (m := m + 1) b χ hχ σ e₀
set_option hygiene false in local notation "hGL" => isConnectedReductive_generalLinear L (Fin (m + 1))
set_option hygiene false in local notation "hGK" => isConnectedReductive_generalLinear K (Fin N)

set_option maxHeartbeats 3200000 in
/-- The unit matching and the finite spherical insertions can be realized
outside one finite level. A common positive scalar compares the trace
formula tests at every enlargement of that level. -/
def CyclicInductionSmoothGeometricComparisonAtLevelsStatement : Prop :=
  have := ‹IsCyclic (L ≃ₐ[K] L)›;
  have := ‹IsGalois K L›;
  CyclicInductionFundamentalLemmaStatement.{u,u} →
  (l + 1).Prime → IsCyclicAlgebra σ (l + 1) →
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
      ∀ s' : Finset (Langlands.Global.FinitePlace K), s ⊆ s' →
        ∀ (f : C_c(AdelicGroupPoints L H, ℂ)) (φ : C_c(AdelicGroupPoints K G, ℂ)),
          CyclicInductionMatchingAtLevel K L (l + 1) b (m + 1) ω μG μH Δ
            (numberFieldLevelPlaces K s') f φ →
          CyclicInductionSimpleExpansions K L (l + 1) b (m + 1) TH iH hiH IH eH hcH
            TG iG hiG IG eG hcG f φ →
            CyclicInductionTraceIdentity K L (l + 1) (m + 1) TH iH hiH IH eH hcH
              TG iG hiG IG eG hcG M c f φ

set_option maxHeartbeats 6500000 in
theorem cyclicInductionSmoothGeometricComparisonAtLevels :
    CyclicInductionSmoothGeometricComparisonAtLevelsStatement K L l m σ b e₀
      TH iH hiH IH eH hcH TG iG hiG IG eG hcG χ hχ hNorm μG μH := by
  intro hFL hPrime hσ hNZ hSign hHaar hFinite T U
  have hUnits := cyclicInductionSphericalUnitMatching (m := m) σ b e₀ χ hχ
    hFL hPrime hσ hNorm hNZ hSign T U
  obtain ⟨S, hTS, _, hUnit⟩ := hUnits
  have hSpherical := cyclicInductionCofiniteSphericalMatching (m := m) σ b e₀ χ hχ
    hFL hPrime hσ hNorm hNZ hSign S U
  obtain ⟨s, hSs, hU, hSpherical⟩ := hSpherical
  let ψ : Q → ℂ := fun z => (quotientUnitaryWeight Γ ω hΓ z : ℂ)
  have hM (f : Lp ℂ 2 μQ) : (M f : Q → ℂ) =ᵐ[μQ] fun z => ψ z * f z := by
    let : BorelSpace Q := positiveRationalQuotient_borelSpace K G TG iG hiG IG eG hcG
    exact quotientCharacterMultiplier_coeFn Γ ω hΓ μQ hω f
  have hLocal (i : Place K) :
      (ω).comp ((AdelicGroupPoints.ofPlace K G i).comp (localGLEquiv K N i).symm.toMonoidHom) =
        (cyclicInductionPlaceCharacter χ hχ i).comp GeneralLinear.determinant :=
    MonoidHom.ext fun g => cyclicInductionAdelicDetCharacter_ofPlace K N χ hχ i g
  have hCompare := cyclicInductionUniformTraceFromExpansions K L (l + 1) b (m + 1)
    TH iH hiH IH eH hcH TG iG hiG IG eG hcG ω μG μH Δ M σ χ ψ
    (numberFieldLevelPlaces K s) hσ hNorm (fun _ => rfl) hω hΓ (fun _ => rfl) hM
    (infinite_mem_numberFieldLevelPlaces K s) hHaar
    (fun p _ => ⟨by rw [(hFinite p).1]; exact finiteIntegralHaar_self K N p,
      by rw [(hFinite p).2]; exact finiteWeilProductHaar_self K L (m + 1) p⟩)
    (cyclicInductionAlgebraFactorProduct K L (l + 1) (m + 1) b χ hχ σ hσ e₀ hNZ hSign)
    (fun p => cyclicInductionPlaceFactor_infinite_square_mul b χ hχ hNorm.hasFiniteOrder σ e₀ p)
    (fun p hp => by
      intro νG νH hνG hνH hMassG hMassH
      let bAt : Module.Basis (Fin (l + 1)) (placeCompletion K (.inr p))
          (LocalBaseChangeAlgebra K L (.inr p)) := b.baseChange (placeCompletion K (.inr p))
      let Matches (ω' : GeneralLinear N (placeCompletion K (.inr p)) →* Circle) : Prop :=
        AreWeightedTransferMatching (algebraRestrictionEmbedding bAt (m + 1)) ω'
          (Δ (.inr p)) νG νH ((glUnitSet K N (.inr p)).indicator 1)
          ((localUnitSet K L (m + 1) (.inr p)).indicator 1)
      have hp₀ : p ∉ S := fun h => hp ((finite_mem_numberFieldLevelPlaces K s p).mpr (hSs h))
      exact (congrArg Matches (hLocal (.inr p))).mpr (hUnit p hp₀ νG νH hνG hνH hMassG hMassH))
  obtain ⟨c, hc, hCompare⟩ := hCompare
  refine ⟨s, c, hTS.trans hSs, hU, hc, hSpherical, fun s' hs => hCompare _ ?_⟩
  intro i hi
  cases i with
  | inl a => exact infinite_mem_numberFieldLevelPlaces K s' a
  | inr p =>
    exact (finite_mem_numberFieldLevelPlaces K s' p).mpr (hs ((finite_mem_numberFieldLevelPlaces K s p).mp hi))

end Langlands.TraceFormula
