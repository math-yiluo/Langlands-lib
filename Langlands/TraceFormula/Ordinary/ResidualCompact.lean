import Langlands.TraceFormula.Ordinary.SpectralCutoff
import Langlands.TraceFormula.Ordinary.CompactProfiles
import Langlands.TraceFormula.Ordinary.WindowMass

/-! # Qualitative residual finiteness and compactness of discrete tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {Y : Fin n → smoothModel F d}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
  (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Disc" => discreteSpectrum F G hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "Y₀" => normOneTangent hs hG ∘ Y

/-- For a single adapted frame, every bounded window of residual eigenrows
retains a positive fraction of its mass on a common compact region. -/
def ResidualWindowMass : Prop :=
  ∃ (d : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom) (K : Subgroup H∞)
    (n : ℕ) (Y : Fin n → smoothModel F d) (J : Finset (Fin n)),
    IsCompact (K : Set H∞) ∧ AdaptedFrame hs K Y J ∧
    ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∀ L : ℝ, 1 ≤ L →
      WindowMassOn hG hs Y U (Cusp)ᗮ L

/-- A single elliptic derivative gives operator-norm approximation on the
canonical discrete spectrum by the bounded eigenrow windows. -/
theorem canonicalCompactTests_of_finiteResidualRows (hY : AdaptedFrame hs K Y J)
    (hK : IsCompact (K : Set H∞)) (hr : mainTerm.FiniteResidualRows hG hs Y) :
    CanonicalCompactTests hG := by
  intro f
  obtain ⟨U, hU, hf⟩ := f.exists_level
  let D : TestCompacts F G := ⟨K, hK, U, hU⟩
  let V := discreteEigenblock hs Y₀ π₀ U
  have hfin (L : ℝ) (hL : 1 ≤ L) : FiniteDimensional ℂ (blockWindow V L) :=
    mainTerm.boundedRows_finite_of_residual hG D hY hr hU hL
  have hn := norm_canonicalL2RightAction hG
  have hc := continuous_canonicalL2RightAction_orbit hG
  have hm : ∀ x, AEStronglyMeasurable (fun g => π₀ g x) dg :=
    fun x => (hc x).aestronglyMeasurable
  let T (a : CompactTest F G) := (smoothAverage hn hc a).comp (Disc).subtypeL
  have hd : fixedIn π₀ (discretePart π₀) (NormalizedDiscrete.finiteLevel U : Set H) ≤
      (⨆ s, V s).topologicalClosure := discreteEigenblock_dense hn
    (hY.discretePart_le_normOne hG hK hn fun y => (hc y).comp (ofInfinite F G).continuous)
  have ht : IsCompactOperator (T f) := by
    refine compact_of_finite_blockWindows (discreteEigenblock_orthogonal hn) hfin (T f)
      (T (ellipticTest hs Y₀ f)) (fun x => hd ?_) ?_
    · refine ⟨?_, fun k hk => SelectedTrace.action_leftFixed π₀ hn dg hm f.val f.integrable
        k (hf k hk) (x : E)⟩
      have he : T f x = (canonicalDiscreteIntegratedAction F G hG f.val f.integrable x : E) := by
        unfold T smoothAverage
        rw [ContinuousLinearMap.comp_apply, integratedOperator_apply,
          coe_canonicalDiscreteIntegratedAction]
        rfl
      rw [he]
      exact (canonicalDiscreteIntegratedAction F G hG f.val f.integrable x).property
    · intro x s v hv
      have hy : SmoothEigenrow hs Y₀ π₀ v s := hv.2
      have hχ : AEStronglyMeasurable (fun g : H => ((1 : H →* Circle) g : ℂ)) dg :=
        aestronglyMeasurable_const
      simpa only [shiftedAction, SelectedFourier.shift_one] using!
        Eigenrow.inner_ellipticTest hs Y₀ hn hm hχ 1 hy.2 f (x : E)
  exact ht.clm_comp (Disc).orthogonalProjectionOnto

/-- Compactness is equivalent to qualitative residual finiteness, for any
adapted frame associated with a compact subgroup. -/
theorem canonicalCompactTests_iff_finiteResidualRows (hY : AdaptedFrame hs K Y J)
    (hK : IsCompact (K : Set H∞)) :
    CanonicalCompactTests hG ↔ mainTerm.FiniteResidualRows hG hs Y :=
  ⟨fun h => mainTerm.finiteResidualRows_of_compactAverages hG (h.averagesOn hs _) hY.1,
    canonicalCompactTests_of_finiteResidualRows hG hY hK⟩

theorem canonicalCompactTests_iff_residualWindowMass :
    CanonicalCompactTests hG ↔ ResidualWindowMass hG := by
  constructor
  · intro h
    obtain ⟨d, hs⟩ := hG.exists_smoothOfRelativeDimension
    obtain ⟨K, n, Y, J, hK, hY⟩ := exists_compact_adaptedFrame hG hs
    exact ⟨d, hs, K, n, Y, J, hK, hY, (mainTerm.finiteResidualRows_iff_windowMass hG hY.1).mp
      ((canonicalCompactTests_iff_finiteResidualRows hG hY hK).mp h)⟩
  · rintro ⟨d, hs, K, n, Y, J, hK, hY, hm⟩
    exact canonicalCompactTests_of_finiteResidualRows hG hY hK
      ((mainTerm.finiteResidualRows_iff_windowMass hG hY.1).mpr hm)

end Langlands.TraceFormula.Ordinary
