import Langlands.TraceFormula.AdelicSmoothingFactorization
import Langlands.TraceFormula.PositiveSplitInfiniteKernels

/-! # Matched smoothing factors on the infinite adelic groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Complex
open scoped Classical CategoryTheory.MonObj ComplexConjugate ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.BaseChange Langlands.Hecke
open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions AdelicGroupAutomorphism

universe u

set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4500

private local instance (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "Wₙ" => weilGroup K L GLₙ

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
    (w : InfinitePlace K) : Algebra w.Completion (LocalBaseChangeAlgebra K L (.inl w)) :=
  LocalBaseChangeAlgebra.algebra K L (.inl w)

set_option hygiene false in
local notation "G₀" => fun w : InfinitePlace K => GeneralLinear n w.Completion

set_option hygiene false in
local notation "W₀" => fun w : InfinitePlace K => GeneralLinear n (LocalBaseChangeAlgebra K L (.inl w))

set_option hygiene false in
local notation "lowerCoordinates" => archimedeanTensorCoordinates K GLₙ
  (fun w => localGLHomeomorph K n (.inl w))

set_option hygiene false in
local notation "upperCoordinates" => archimedeanTensorCoordinates K Wₙ
  (fun w => localPointsHomeomorph K L n (.inl w))

private theorem hasCompactSupport_pi_tensor {J : Type u} [Fintype J] {X : J → Type u}
    [∀ j, TopologicalSpace (X j)] [∀ j, R1Space (X j)]
    (f : (j : J) → X j → ℂ) (h : ∀ j, HasCompactSupport (f j)) :
    HasCompactSupport (fun x : (j : J) → X j => ∏ j, f j (x j)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun j => h j)
  intro x hx
  exact Set.mem_univ_pi.mpr fun j => subset_tsupport _
    (fun hj => hx (Finset.prod_eq_zero (Finset.mem_univ j) hj))

set_option backward.isDefEq.respectTransparency false in
/-- With every infinite place split, local positive smoothing kernels combine
to plot-smooth adelic factors for the product Haar measures. Their powers
factor into concordant local powers. -/
def SplitAdelicInfiniteFactorsStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (sigma : L ≃ₐ[K] L) (n m : ℕ) (_hW : IsConnectedReductive Wₙ),
    (∀ w : InfinitePlace K, IsCyclicShiftSplit K L w.Completion sigma (m + 1)) →
    ∀ (lowerHaar : (w : InfinitePlace K) → Measure (GeneralLinear n w.Completion))
      [∀ w, (lowerHaar w).IsHaarMeasure] (target : (w : InfinitePlace K) → G₀ w),
    ∃ (upperHaar : (w : InfinitePlace K) → Measure (W₀ w))
      (g : (w : InfinitePlace K) → G₀ w → ℂ) (f : (w : InfinitePlace K) → W₀ w → ℂ),
    (∀ w, (upperHaar w).IsHaarMeasure) ∧
    let mG := Measure.map (lowerCoordinates).symm (Measure.pi lowerHaar)
    let mW := Measure.map (upperCoordinates).symm (Measure.pi upperHaar)
    let aG : InfiniteAdelicGroupPoints K GLₙ → ℂ := fun x => ∏ w, g w (lowerCoordinates x w)
    let aW : InfiniteAdelicGroupPoints K Wₙ → ℂ := fun x => ∏ w, f w (upperCoordinates x w)
    mG.IsHaarMeasure ∧ mW.IsHaarMeasure ∧
    (∀ w, Continuous (g w) ∧ HasCompactSupport (g w) ∧ Continuous (f w) ∧ HasCompactSupport (f w)) ∧
    aG ∈ InfinitePlotSmoothFunctions K GLₙ ∧ aW ∈ InfinitePlotSmoothFunctions K Wₙ ∧
    Continuous aG ∧ HasCompactSupport aG ∧ Continuous aW ∧ HasCompactSupport aW ∧
    (∀ x, aG x⁻¹ = conj (aG x)) ∧ (∀ x, aW x⁻¹ = conj (aW x)) ∧
    (∀ x : AdelicGroupPoints K Wₙ,
      aW (AdelicGroupPoints.infinite K Wₙ (adelicAut K (unitGaloisAut K L GLₙ sigma) x)) =
        aW (AdelicGroupPoints.infinite K Wₙ x)) ∧
    ∀ k,
      (positiveConvolutionPower mG aG k = fun x =>
        ∏ w, positiveConvolutionPower (lowerHaar w) (g w) k (lowerCoordinates x w)) ∧
      (positiveConvolutionPower mW aW k = fun x =>
        ∏ w, positiveConvolutionPower (upperHaar w) (f w) k (upperCoordinates x w)) ∧
      ∀ w, AreConcordant (F := w.Completion) (localGalois K L sigma (.inl w))
          (m + 1) (lowerHaar w) (upperHaar w)
          (positiveConvolutionPower (upperHaar w) (f w) k)
          (positiveConvolutionPower (lowerHaar w) (g w) k) ∧
        (∀ x, 0 ≤ (positiveConvolutionPower (lowerHaar w) (g w) k x).re ∧
          (positiveConvolutionPower (lowerHaar w) (g w) k x).im = 0) ∧
        0 < (positiveConvolutionPower (lowerHaar w) (g w) k (target w)).re

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
theorem splitAdelicInfiniteFactors : SplitAdelicInfiniteFactorsStatement.{u} := by
  intro K L _ _ _ _ _ sigma n m hW hSplit lowerHaar _ target
  let := fun w : InfinitePlace K => InfinitePlaceGroupPoints.completionRCLike K w
  let : ∀ w : InfinitePlace K, SecondCountableTopology w.Completion :=
    infiniteCompletion_secondCountableTopology K
  let : ∀ w : InfinitePlace K, LocallyCompactSpace (Matrix (Fin n) (Fin n) w.Completion) :=
    fun w => inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
  let : ∀ w, LocallyCompactSpace (G₀ w) := fun _ => Units.isOpenEmbedding_val.locallyCompactSpace
  let : ∀ w : InfinitePlace K, SecondCountableTopology (Matrix (Fin n) (Fin n) w.Completion) :=
    fun w => inferInstanceAs (SecondCountableTopology (Fin n → Fin n → w.Completion))
  let : ∀ w, SecondCountableTopology (G₀ w) :=
    fun _ => Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  have hLocal (w : InfinitePlace K) := positiveSplitInfiniteKernels K L w sigma n m
    (hSplit w) (lowerHaar w) (target w)
  choose split hShift bump hHaar hContinuous hSupport hSeedSymm hLowerSymm hLocalInv hMatch using hLocal
  let coords (w : InfinitePlace K) : W₀ w ≃ₜ* (Fin (m + 1) → G₀ w) :=
    infiniteSplitMatrixCoordinates K L w n m (split w)
  let upperHaar w := Measure.map (coords w).symm (Measure.pi fun _ : Fin (m + 1) => lowerHaar w)
  let lowerKernel w := positiveConvolutionPowerKernel (lowerHaar w) (bump w) m
  let g : (w : InfinitePlace K) → G₀ w → ℂ := fun w => (lowerKernel w).val
  let f : (w : InfinitePlace K) → W₀ w → ℂ := fun w x => ∏ j, (bump w).val (coords w x j)
  let : ∀ w, (upperHaar w).IsHaarMeasure := hHaar
  let : ∀ w, LocallyCompactSpace (W₀ w) :=
    fun w => (coords w).toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : ∀ w, SecondCountableTopology (W₀ w) :=
    fun w => (coords w).toHomeomorph.secondCountableTopology
  let eG : InfiniteAdelicGroupPoints K GLₙ ≃ₜ* ((w : InfinitePlace K) → G₀ w) := lowerCoordinates
  let eW : InfiniteAdelicGroupPoints K Wₙ ≃ₜ* ((w : InfinitePlace K) → W₀ w) := upperCoordinates
  let mG := Measure.map eG.symm (Measure.pi lowerHaar)
  let mW := Measure.map eW.symm (Measure.pi upperHaar)
  let : mG.IsHaarMeasure :=
    eG.symm.isHaarMeasure_map (Measure.pi lowerHaar)
  let : mW.IsHaarMeasure :=
    eW.symm.isHaarMeasure_map (Measure.pi upperHaar)
  have hMapG : mG.map eG = Measure.pi lowerHaar :=
    MeasurableEquiv.map_map_symm eG.toHomeomorph.toMeasurableEquiv
  have hMapW : mW.map eW = Measure.pi upperHaar :=
    MeasurableEquiv.map_map_symm eW.toHomeomorph.toMeasurableEquiv
  let aG : InfiniteAdelicGroupPoints K GLₙ → ℂ := fun x => ∏ w, g w (eG x w)
  let aW : InfiniteAdelicGroupPoints K Wₙ → ℂ := fun x => ∏ w, f w (eW x w)
  have hGCont (w : InfinitePlace K) : Continuous (g w) := (lowerKernel w).property.1.continuous
  have hGCpt (w : InfinitePlace K) : HasCompactSupport (g w) := (lowerKernel w).property.2
  have hWCont (w : InfinitePlace K) : Continuous (f w) := hContinuous w
  have hWCpt (w : InfinitePlace K) : HasCompactSupport (f w) := hSupport w
  have hGSmooth : aG ∈ InfinitePlotSmoothFunctions K GLₙ := by
    have h := archimedeanMatrixTensor_plotSmooth K GLₙ
      (GroupScheme.isConnectedReductive_generalLinear K (Fin n)) n (fun _ => 1)
      (fun w _ => (Pi.evalMonoidHom G₀ w).comp eG.toMonoidHom)
      (fun w _ => (continuous_apply w).comp eG.continuous)
      (fun w _ => lowerKernel w)
    change (fun x => ∏ w, ∏ _ : Fin 1, (lowerKernel w).val (eG x w)) ∈
      InfinitePlotSmoothFunctions K GLₙ at h
    change (fun x => ∏ w, (lowerKernel w).val (eG x w)) ∈ InfinitePlotSmoothFunctions K GLₙ
    simpa only [Fin.prod_univ_one] using h
  have hWSmooth : aW ∈ InfinitePlotSmoothFunctions K Wₙ :=
    archimedeanMatrixTensor_plotSmooth K Wₙ hW n (fun _ => m + 1)
      (fun w j => (Pi.evalMonoidHom (fun _ : Fin (m + 1) => G₀ w) j).comp
        ((coords w).toMonoidHom.comp ((Pi.evalMonoidHom W₀ w).comp eW.toMonoidHom)))
      (fun w j => (continuous_apply j).comp
        ((coords w).continuous.comp ((continuous_apply w).comp eW.continuous)))
      (fun w _ => bump w)
  refine ⟨upperHaar, g, f, hHaar, inferInstance, inferInstance,
    fun w => ⟨hGCont w, hGCpt w, hWCont w, hWCpt w⟩, hGSmooth, hWSmooth, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact continuous_finsetProd _ (fun w _ => (hGCont w).comp
      ((continuous_apply w).comp eG.continuous))
  · exact (hasCompactSupport_pi_tensor g hGCpt).comp_homeomorph eG.toHomeomorph
  · exact continuous_finsetProd _ (fun w _ => (hWCont w).comp
      ((continuous_apply w).comp eW.continuous))
  · exact (hasCompactSupport_pi_tensor f hWCpt).comp_homeomorph eW.toHomeomorph
  · intro x
    change (∏ w, (lowerKernel w).val (eG x⁻¹ w)) = conj (∏ w, (lowerKernel w).val (eG x w))
    simp only [map_inv, Pi.inv_apply, map_prod]
    exact Finset.prod_congr rfl (fun w _ => hLowerSymm w (eG x w))
  · intro x
    change (∏ w, ∏ j, (bump w).val (coords w (eW x⁻¹ w) j)) =
      conj (∏ w, ∏ j, (bump w).val (coords w (eW x w) j))
    simp only [map_inv, Pi.inv_apply, hSeedSymm, map_prod]
  · intro x
    apply Finset.prod_congr rfl
    intro w _
    simp only [archimedeanTensorCoordinates_apply, ← AdelicGroupPoints.atInfinitePlace_eq_atPlace_infinite]
    change f w (localPointsEquiv K L n (.inl w)
      (AdelicGroupPoints.atPlace K Wₙ (.inl w)
        (AdelicGroupPoints.map K Wₙ Wₙ (unitGaloisAut K L GLₙ sigma).asIso.hom x))) = _
    rw [AdelicGroupPoints.atPlace_map, localPointsEquiv_twist]
    exact hLocalInv w _
  · intro k
    exact ⟨finiteProductSmoothingPowers lowerHaar mG eG g hMapG hGCont hGCpt k,
      finiteProductSmoothingPowers upperHaar mW eW f hMapW hWCont hWCpt k,
      fun w => hMatch w k⟩

end Langlands.TraceFormula
