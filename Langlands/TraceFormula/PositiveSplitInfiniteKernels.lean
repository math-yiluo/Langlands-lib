import Langlands.Automorphic.GroupSchemeFiniteLevelSlices
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Global.InfiniteAdelicModularCharacter
import Langlands.TraceFormula.InfiniteSplitSmoothingPowers
import Langlands.TraceFormula.NonnegativeSmoothingPowers
import Langlands.TraceFormula.PositiveSymmetricSmoothKernel

/-! # Positive smooth matching kernels at split infinite places -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Complex
open scoped Classical CategoryTheory.MonObj ComplexConjugate ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.TraceFormula

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.Hecke
open Langlands.LinearLieGroup

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Smooth kernels of continuous infinite adelic matrix coordinates give a
plot-smooth product on the original infinite adelic group. -/
theorem archimedeanMatrixTensor_plotSmooth
    (K : Type u) [Field K] [NumberField K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (n : ℕ)
    (factors : InfinitePlace K → ℕ) :
    letI := fun w : InfinitePlace K => InfinitePlaceGroupPoints.completionRCLike K w
    ∀ (coord : (w : InfinitePlace K) → Fin (factors w) →
      InfiniteAdelicGroupPoints K G →* GeneralLinear n w.Completion),
      (∀ w j, Continuous (coord w j)) →
    ∀ (kernel : (w : InfinitePlace K) → Fin (factors w) →
      smoothCompactKernels (Matrix (Fin n) (Fin n) w.Completion) (GeneralLinear n w.Completion)),
      (fun x => ∏ w, ∏ j, (kernel w j).val (coord w j x)) ∈ InfinitePlotSmoothFunctions K G := by
  let := fun w : InfinitePlace K => InfinitePlaceGroupPoints.completionRCLike K w
  intro coord hContinuous kernel
  let := InfiniteAdelicGroupPoints.reductiveChartedSpace K G hG
  let := InfiniteAdelicGroupPoints.reductiveLieGroup K G hG
  let M := InfiniteAdelicGroupPoints.smoothModel K hG.smoothDimension
  let : FiniteDimensional ℝ M := inferInstance
  let haar : Measure (InfiniteAdelicGroupPoints K G) := Measure.haar
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
    constructor
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff
  let test (x : InfiniteAdelicGroupPoints K G) := ∏ w, ∏ j, (kernel w j).val (coord w j x)
  change G.IsPlotSmooth (CommAlgCat.of K (NumberField.InfiniteAdeleRing K))
    (B := NumberField.mixedEmbedding.mixedSpace K)
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom test
  apply (InfiniteAdelicGroupPoints.reductive_isPlotSmooth_iff_contMDiff K G hG test).2
  apply contMDiff_finsetProd
  intro w _
  apply contMDiff_finsetProd
  intro j _
  have hCoord := finiteDimensionalUnitHomSmooth M (InfiniteAdelicGroupPoints K G)
    (Matrix (Fin n) (Fin n) w.Completion) haar (coord w j) (hContinuous w j)
  exact (kernel w j).property.1.comp hCoord

set_option hygiene false in
local notation "A" => (placeCompletion K (.inl w) : Type u)

set_option hygiene false in
local notation "B" => LocalBaseChangeAlgebra K L (.inl w)

set_option hygiene false in
local notation "Mat" => Matrix (Fin n) (Fin n) w.Completion

set_option hygiene false in
local notation "G₀" => GeneralLinear n w.Completion

private local instance (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
    (w : InfinitePlace K) : Algebra w.Completion B := LocalBaseChangeAlgebra.algebra K L (.inl w)

private local instance (K : Type u) [Field K] [NumberField K] (w : InfinitePlace K) :
    SecondCountableTopology w.Completion := infiniteCompletion_secondCountableTopology K w

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- One smooth real nonnegative kernel gives the upper split tensor and the
lower convolution kernel. The tests match through all powers, and the lower
powers are positive at the chosen point. -/
def PositiveSplitInfiniteKernelsStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L] [FiniteDimensional K L]
    (w : InfinitePlace K) (sigma : L ≃ₐ[K] L) (n m : ℕ),
    IsCyclicShiftSplit K L A sigma (m + 1) →
    letI := fun place : InfinitePlace K => InfinitePlaceGroupPoints.completionRCLike K place
    letI : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
    letI : LocallyCompactSpace G₀ := Units.isOpenEmbedding_val.locallyCompactSpace
    letI : SecondCountableTopology Mat :=
      inferInstanceAs (SecondCountableTopology (Fin n → Fin n → w.Completion))
    letI : SecondCountableTopology G₀ := Units.isOpenEmbedding_val.isInducing.secondCountableTopology
    ∀ (lowerHaar : Measure G₀) [lowerHaar.IsHaarMeasure] (target : G₀),
    ∃ (c : B ≃ₐ[A] (Fin (m + 1) → A)),
      (∀ y : B, c (localGalois K L sigma (.inl w) y) =
        fun j => c y (finRotate (m + 1) j)) ∧
    ∃ (bump : smoothCompactKernels Mat G₀),
    let coords := infiniteSplitMatrixCoordinates K L w n m c
    let upperHaar := Measure.map coords.symm (Measure.pi fun _ : Fin (m + 1) => lowerHaar)
    let upperTest : GeneralLinear n B → ℂ := fun g => ∏ j, bump.val (coords g j)
    let lowerTest := positiveConvolutionPowerKernel lowerHaar bump m
    upperHaar.IsHaarMeasure ∧ Continuous upperTest ∧ HasCompactSupport upperTest ∧
    (∀ g, bump.val g⁻¹ = conj (bump.val g)) ∧
    (∀ g, lowerTest.val g⁻¹ = conj (lowerTest.val g)) ∧
    (∀ g, upperTest (entrywiseAut (localGalois K L sigma (.inl w)) n g) = upperTest g) ∧
    ∀ k,
      AreConcordant (F := w.Completion) (localGalois K L sigma (.inl w))
        (m + 1) lowerHaar upperHaar
        (positiveConvolutionPower upperHaar upperTest k)
        (positiveConvolutionPower lowerHaar lowerTest.val k) ∧
      (∀ g, 0 ≤ (positiveConvolutionPower lowerHaar lowerTest.val k g).re ∧
        (positiveConvolutionPower lowerHaar lowerTest.val k g).im = 0) ∧
      0 < (positiveConvolutionPower lowerHaar lowerTest.val k target).re

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem positiveSplitInfiniteKernels : PositiveSplitInfiniteKernelsStatement.{u} := by
  intro K L _ _ _ _ _ w sigma n m hSplit lowerHaar _ target
  let := fun place : InfinitePlace K => InfinitePlaceGroupPoints.completionRCLike K place
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.Completion))
  let : LocallyCompactSpace G₀ := Units.isOpenEmbedding_val.locallyCompactSpace
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → w.Completion))
  let : SecondCountableTopology G₀ := Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  obtain ⟨c, hShift⟩ := hSplit
  obtain ⟨bump, hSign, hInverse, hOne, hTarget⟩ :=
    positiveSymmetricSmoothKernel Mat G₀ {target} isCompact_singleton
  have hBaseSymm (g : G₀) : bump.val g⁻¹ = conj (bump.val g) := by
    rw [hInverse]
    exact Complex.ext rfl (by simp only [conj_im, (hSign g).2, neg_zero])
  have hAdjoint : adjointGardingKernel bump = bump := by
    apply Subtype.ext
    funext g
    change conj (bump.val g⁻¹) = bump.val g
    rw [hBaseSymm, conj_conj]
  let lowerTest := positiveConvolutionPowerKernel lowerHaar bump m
  have hLowerAdjoint : adjointGardingKernel lowerTest = lowerTest := by
    change adjointGardingKernel (positiveConvolutionPowerKernel lowerHaar bump m) =
      positiveConvolutionPowerKernel lowerHaar bump m
    rw [adjoint_positiveConvolutionPowerKernel, hAdjoint]
  have hLowerSymm (g : G₀) :
      lowerTest.val g⁻¹ = conj (lowerTest.val g) := by
    have h := congrArg (fun f : smoothCompactKernels Mat G₀ =>
      f.val g⁻¹) hLowerAdjoint
    change conj (lowerTest.val g⁻¹⁻¹) = lowerTest.val g⁻¹ at h
    simpa only [inv_inv] using h.symm
  let coords := infiniteSplitMatrixCoordinates K L w n m c
  have hCoords (g : GeneralLinear n B) (j : Fin (m + 1)) :
      coords (entrywiseAut (localGalois K L sigma (.inl w)) n g) j =
        coords g (finRotate (m + 1) j) := by
    apply Units.ext
    apply Matrix.ext
    intro a b
    exact congrFun (hShift (g a b)) j
  have hInv (g : GeneralLinear n B) :
      (∏ j, bump.val (coords (entrywiseAut (localGalois K L sigma (.inl w)) n g) j)) =
        ∏ j, bump.val (coords g j) := by
    simp only [hCoords]
    exact Fintype.prod_equiv (finRotate (m + 1)) _ _ (fun _ => rfl)
  obtain ⟨hHaar, hUpper, _, hMatch⟩ :=
    infiniteSplitSmoothingPowers K L w sigma n m c hShift lowerHaar bump.val
      bump.property.1.continuous bump.property.2
  have hLower := nonnegativeSmoothingPowers lowerHaar bump.val
    bump.property.1.continuous bump.property.2 hSign m
  refine ⟨c, hShift, bump, hHaar, hUpper.1, hUpper.2, hBaseSymm, hLowerSymm, hInv, fun k => ?_⟩
  have hPower := nonnegativeSmoothingPowers lowerHaar lowerTest.val
    lowerTest.property.1.continuous lowerTest.property.2 hLower.1 k
  exact ⟨hMatch k, hPower.1, hPower.2 target (hLower.2 1 hOne hOne)
    (hLower.2 target hOne (hTarget target (Set.mem_singleton target)))⟩

end Langlands.TraceFormula
