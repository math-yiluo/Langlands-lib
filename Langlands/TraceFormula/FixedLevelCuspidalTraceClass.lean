import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalSmoothTraceClassReduction
import Langlands.Automorphic.GroupSchemeCuspidalConvolutionCompact
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.AdelicSmoothingConvolution

/-! # Trace class for smooth fixed-level cuspidal smoothing -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]

local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G

private local instance finiteMeasurableSpace : MeasurableSpace Af := borel _
private local instance finiteBorelSpace : BorelSpace Af := ⟨rfl⟩

variable [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (Z : CommGroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (central : IsCentral i)

local notation "μ" => (Measure.haar : Measure A)

set_option maxHeartbeats 2400000 in
/-- Smooth compactly supported adelic tests act by trace-class operators on
the full cuspidal space of a connected reductive group. -/
theorem smoothCuspidalIntegratedAction_isTraceClass
    [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
    (test : C_c(A, ℂ)) (hIntegrable : Integrable test μ) (hTest : IsAdelicTestFunction F G test) :
    IsTraceClass (fullAEL2CuspidalIntegratedAction F G hPD hG Z i hi I e central μ
      test hIntegrable) := by
  obtain ⟨_, initial, hInitial⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  let hSmooth := hG.smoothDimension_spec
  obtain ⟨_, linear, hRank, hClosed, _⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup
    initial hInitial hSmooth (adelicDifferentialCommutator_of_smooth F G hSmooth)
  exact groupSchemeFullAEL2CuspidalSmoothTraceClass_of_convolution integratedActionConvolution
    F G hPD hG Z i hi I e central
    (fun f hf h => (groupSchemeCuspidalConvolutionCompact Z i hi I e central hG linear hPD
      hRank hClosed f hf h).1)
    test hIntegrable hTest

/-- A plot-smooth compact archimedean factor paired with the normalized
indicator of a compact open finite level gives a trace-class level operator
for any product decomposition of the ambient Haar measure. -/
def FixedLevelCuspidalTraceClassStatement : Prop :=
  ∀ [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
    (mInf : Measure A∞) [mInf.IsHaarMeasure] (mFin : Measure Af) [mFin.IsHaarMeasure]
    (hProduct : MeasurePreserving (AdelicGroupPoints.split F G).symm (mInf.prod mFin) μ)
    (f : A∞ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f),
    f ∈ InfinitePlotSmoothFunctions F G →
    ∀ (level : OpenSubgroup Af) (hLevel : IsCompact (level : Set Af)),
      IsTraceClass (adelicSmoothingAction F G mInf mFin μ hProduct hf hs hPD hG Z i hi I e central
        (HeckeAlgebra.normalizedIndicator mFin level hLevel) 0)

set_option maxHeartbeats 1900000 in
theorem fixedLevelCuspidalTraceClass :
    FixedLevelCuspidalTraceClassStatement F G hPD hG Z i hi I e central := by
  intro _ mInf _ mFin _ hProduct f hf hs hSmooth level hLevel
  let indicator := HeckeAlgebra.normalizedIndicator mFin level hLevel
  let test := adelicSmoothingCompactTest F G mInf mFin hf hs indicator 0
  have hValue (x : A) :
      test x = f (AdelicGroupPoints.infinite F G x) * indicator (AdelicGroupPoints.finite F G x) := by
    rw [adelicSmoothingCompactTest_apply, adelicSmoothingWeight, positiveConvolutionPower_zero]
  have hBiInvariant :
      (∀ a : level, ∀ x : Af, indicator ((a : Af) * x) = indicator x) ∧
      (∀ a : level, ∀ x : Af, indicator (x * (a : Af)) = indicator x) :=
    HeckeAlgebra.normalizedIndicator_mem_biInvariant mFin level hLevel
  have hTest : IsAdelicTestFunction F G test := by
    refine ⟨⟨test.continuous, ?_, level.toSubgroup, level.isOpen, ?_⟩, test.hasCompactSupport,
      level.toSubgroup, level.isOpen, ?_⟩
    · intro b
      have hSlice : functionInfiniteSlice F G (test : A → ℂ) b = indicator b • f := by
        funext a
        rw [functionInfiniteSlice, hValue, AdelicGroupPoints.infinite_pair,
          AdelicGroupPoints.finite_pair, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hSlice]
      exact (InfinitePlotSmoothFunctions F G).smul_mem _ hSmooth
    · intro a ha x
      rw [hValue, hValue, map_mul, map_mul, AdelicGroupPoints.infinite_ofFinite,
        AdelicGroupPoints.finite_ofFinite, mul_one, hBiInvariant.2 ⟨a, ha⟩]
    · intro a ha x
      rw [hValue, hValue, map_mul, map_mul, AdelicGroupPoints.infinite_ofFinite,
        AdelicGroupPoints.finite_ofFinite, one_mul, hBiInvariant.1 ⟨a, ha⟩]
  exact smoothCuspidalIntegratedAction_isTraceClass F G hPD hG Z i hi I e central test
    (adelicSmoothingWeight_integrable F G mInf mFin μ hProduct hf hs indicator 0) hTest

end Langlands.TraceFormula
