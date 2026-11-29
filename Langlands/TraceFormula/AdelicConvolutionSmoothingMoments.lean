import Langlands.Analysis.TraceClassHilbertSchmidtProof
import Langlands.TraceFormula.AdelicSmoothingConvolution
import Langlands.TraceFormula.AdelicSmoothingTraceClass
import Langlands.TraceFormula.QuotientL2FixedLevelSmoothing

/-! # Adelic convolution tests for cuspidal smoothing moments -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.Global.PositiveRealTorus
open Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Hecke

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

local notation "A∞" => InfiniteAdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G

private local instance finiteMeasurableSpace : MeasurableSpace Af := borel _
private local instance finiteBorelSpace : BorelSpace Af := ⟨rfl⟩

variable (mInf : Measure (InfiniteAdelicGroupPoints F G)) [mInf.IsHaarMeasure]
  (mFin : Measure (FiniteAdelicGroupPoints F G)) [mFin.IsHaarMeasure]
  (m : Measure (AdelicGroupPoints F G))
  (hProduct : MeasurePreserving (AdelicGroupPoints.split F G).symm (mInf.prod mFin) m)
  {f : InfiniteAdelicGroupPoints F G → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (Z : CommGroupScheme (Spec (CommRingCat.of F))) (i : Z.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : Z.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hz : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (K : OpenSubgroup (FiniteAdelicGroupPoints F G))
  (hK : IsCompact (K : Set (FiniteAdelicGroupPoints F G))) (g : HeckeAlgebra mFin)

local notation "H" => Lp ℂ 2 (positiveRationalQuotientHaarMeasure F G Z i)
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG Z i hi I e hz
local notation "Q" => quotientL2SmoothingAction F G mInf mFin m hProduct hf hs Z i hi I e hz
local notation "R" => adelicSmoothingAction F G mInf mFin m hProduct hf hs hPD hG Z i hi I e hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Compression of quotient smoothing after a commuting bounded map commutes with
increasing the power by means of the cuspidal level operator. -/
theorem compressedQuotientL2Smoothing_mul_pow
    (hg : ∀ a : K, ∀ x, g (x * (a : Af)) = g x)
    (U : H →L[ℂ] H) (hU : Commute U (Q (HeckeAlgebra.normalizedIndicator mFin K hK) 0))
    (j : ℕ) :
    let q := HeckeAlgebra.normalizedIndicator mFin K hK
    ((S).orthogonalProjectionOnto ∘L (Q g 0 ∘L U) ∘L (S).subtypeL) * (R q 0) ^ j =
      (S).orthogonalProjectionOnto ∘L (Q g j ∘L U) ∘L (S).subtypeL := by
  intro q
  have hpow := quotientL2FixedLevelSmoothingPowers F G mInf mFin m hProduct hf hs Z i hi I e hz
    K hK g hg U hU j
  have hsub := subtypeL_comp_adelicSmoothingAction_pow F G mInf mFin m hProduct hf hs Z i hi I e hz
    hPD hG q 0 j
  have hcomp := congrArg (fun T : H →L[ℂ] H => T ∘L (S).subtypeL) hpow
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] at hcomp ⊢
  rw [hsub, hcomp]

/-- The level kernel and the smoothing tensor at index `k` are Hilbert–Schmidt on
cuspidal `L²` when the level kernel is trace class. Their convolution gives the same
ordinary and compressed twisted operators as the smoothing moments of order `k+1`. -/
def AdelicConvolutionSmoothingMomentsStatement : Prop :=
  (∀ a : K, ∀ x, g ((a : Af) * x) = g x) →
  (∀ a : K, ∀ x, g (x * (a : Af)) = g x) →
  let q := HeckeAlgebra.normalizedIndicator mFin K hK
  let T := R q 0
  IsTraceClass T →
  let a := adelicSmoothingCompactTest F G mInf mFin hf hs q 0
  ∀ k : ℕ,
    let b := adelicSmoothingCompactTest F G mInf mFin hf hs g k
    let w := convolutionIntegral m a b
    (∀ ha : Integrable a m, IsHilbertSchmidt
      (fullAEL2CuspidalIntegratedAction F G hPD hG Z i hi I e hz m a ha)) ∧
    (∀ hb : Integrable b m, IsHilbertSchmidt
      (fullAEL2CuspidalIntegratedAction F G hPD hG Z i hi I e hz m b hb)) ∧
    ∃ hw : Integrable w m,
      R g 0 * T ^ (k + 1) = fullAEL2CuspidalIntegratedAction F G hPD hG Z i hi I e hz m w hw ∧
      ∀ (U : H →L[ℂ] H), Commute U (Q q 0) →
        ((S).orthogonalProjectionOnto ∘L (Q g 0 ∘L U) ∘L (S).subtypeL) * T ^ (k + 1) =
          (S).orthogonalProjectionOnto ∘L
            (haarQuotientL2IntegratedAction F G Z i hi I e hz m w hw ∘L U) ∘L (S).subtypeL

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem adelicConvolutionSmoothingMoments :
    AdelicConvolutionSmoothingMomentsStatement F G mInf mFin m hProduct hf hs hPD hG Z i hi I e hz
      K hK g := by
  intro hLeft hRight q T hTC a k b w
  have hTCg := adelicSmoothingTraceClass F G mInf mFin m hProduct hf hs hPD hG Z i hi I e hz
    K hK g hLeft hRight hTC k
  refine ⟨fun _ => isHilbertSchmidt_of_isTraceClass T hTC,
    fun _ => isHilbertSchmidt_of_isTraceClass (R g k) hTCg, ?_⟩
  have hconv : w = adelicSmoothingWeight F G mInf f g (k + 1) :=
    adelicSmoothingConvolution F G mInf mFin hf hs m K hK g k hProduct hLeft
  have hw : Integrable w m := hconv.symm ▸
    adelicSmoothingWeight_integrable F G mInf mFin m hProduct hf hs g (k + 1)
  have hActs {v : A → ℂ} (hv : Integrable v m)
      (h : v = adelicSmoothingWeight F G mInf f g (k + 1)) :
      fullAEL2CuspidalIntegratedAction F G hPD hG Z i hi I e hz m v hv = R g (k + 1) ∧
      haarQuotientL2IntegratedAction F G Z i hi I e hz m v hv = Q g (k + 1) := by
    subst v
    exact ⟨rfl, rfl⟩
  obtain ⟨hOrdinary, hAmbient⟩ := hActs hw hconv
  refine ⟨hw, ?_, ?_⟩
  · rw [hOrdinary]
    simpa only [mul_one] using adelicFixedLevelSmoothingPowers F G mInf mFin m hProduct hf hs
      hPD hG Z i hi I e hz K hK g hRight 1 (Commute.one_left T) (k + 1)
  · intro U hU
    rw [hAmbient]
    exact compressedQuotientL2Smoothing_mul_pow F G mInf mFin m hProduct hf hs hPD hG Z i hi I e hz
      K hK g hRight U hU (k + 1)

end Langlands.TraceFormula
