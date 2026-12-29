import Langlands.TraceFormula.Ordinary.CompactBlockCriterion
import Langlands.TraceFormula.Ordinary.ConvolutionProfile
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators
import Langlands.Global.AdelicTestConvolution
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! Compactness of smooth left compact-finite tests on the discrete spectrum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.AdelicSiegelFactors Langlands.CompactIwasawa
open Langlands.Stabilization.Geometric
open scoped Manifold ContDiff ComplexConjugate
open Langlands.Global.AdelicGardingApproximation
open ContinuousLinearMap (adjoint)

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)

section Kernels

variable (hG : IsConnectedReductive G)

/-- Conjugate inversion on the smooth compact adelic tests. -/
def adjointCompactTest (f : CompactTest F G) : CompactTest F G := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG.smoothDimension_spec
  have hf := isAdelicTestFunction_comp_inv hG.smoothDimension_spec f.property
  have hj : IsAdelicTestFunction F G (fun x => conj (f.val x⁻¹)) := by
    obtain ⟨L, hLo, hL⟩ := hf.1.2.2
    obtain ⟨U, hUo, hU⟩ := hf.2.2
    refine ⟨⟨Complex.continuous_conj.comp hf.1.1, ?_, L, hLo, ?_⟩,
      hf.2.1.comp_left (map_zero _), U, hUo, ?_⟩
    · intro b
      apply (isPlotSmooth_iff_contMDiff F G hG.smoothDimension_spec _).2
      exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff (n := ∞)).contMDiff.comp
        ((isPlotSmooth_iff_contMDiff F G hG.smoothDimension_spec _).1 (hf.1.2.1 b))
    · exact fun l hl x => congrArg (starRingEnd ℂ) (hL l hl x)
    · exact fun l hl x => congrArg (starRingEnd ℂ) (hU l hl x)
  exact ⟨_, hj⟩

/-- The convolution kernel for the operator times its adjoint. -/
def squareCompactTest (f : CompactTest F G) : CompactTest F G :=
  ⟨_, isAdelicTestFunction_convolutionIntegral hG.smoothDimension_spec f.property
    (adjointCompactTest hG f).property⟩

local notation "A" => canonicalL2IntegratedAction hG

theorem integrated_adjointCompactTest (f : CompactTest F G) :
    A (adjointCompactTest hG f).val (adjointCompactTest hG f).integrable =
      adjoint (A f.val f.integrable) := by
  let : (dg).IsMulRightInvariant := adelicHaarUnimodularity.2 F G hG
  let : (dg).IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dg
  exact integratedIsometricAction_conjInv dg (canonicalL2BoundedRightAction hG)
    (norm_canonicalL2RightAction hG)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
    f.val f.integrable (adjointCompactTest hG f).integrable

theorem integrated_squareCompactTest (f : CompactTest F G) :
    A (squareCompactTest hG f).val (squareCompactTest hG f).integrable =
      A f.val f.integrable ∘L adjoint (A f.val f.integrable) := by
  rw [← integrated_adjointCompactTest]
  exact (integratedActionConvolution H E dg (canonicalL2BoundedRightAction hG)
    (norm_canonicalL2RightAction hG)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
    f.val (adjointCompactTest hG f).val f.integrable (adjointCompactTest hG f).integrable).choose_spec

end Kernels

variable [IsAffineHom G.X.hom] {D : InductionData F G}

local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

include hi hν in
/-- Compactness of a left compact-finite smooth test on the whole discrete spectrum. -/
theorem LeftCompactFinite.compact
    (hK : IsParabolicIwasawaCompact F G (Standard.parabolicScheme i ν ∅)
      (Standard.parabolicHom i ν ∅) D.K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j D.K)
    (hr : 0 < D.N) {a : ℕ} (atlas : NormOneLieAtlas F G D.hsmooth a)
    {t : CompactTest F G} (ht : LeftCompactFinite D.K t) :
    IsCompactOperator (canonicalDiscreteIntegratedAction F G D.hG t.val t.integrable) := by
  obtain ⟨B, hB, ho, hd⟩ := exists_orthogonal_irreducible_family π₀ (norm_canonicalL2RightAction D.hG)
  let W (b : B) := b.val
  let R := canonicalL2IntegratedAction D.hG t.val t.integrable
  have hw (b : B) : IsIrreducibleSubrepresentation π₀ (W b) := hB _ b.property
  have hwo : Pairwise fun b c => W b ⟂ W c := fun b c h =>
    ho b.property c.property (fun e => h (Subtype.ext e))
  have ha (b : B) (x : E) (hx : x ∈ W b) : adjoint R x ∈ W b := by
    rw [show adjoint R = _ from (integrated_adjointCompactTest D.hG t).symm]
    exact (integrated_mem_translateSpace D.hG (hw b) (adjointCompactTest D.hG t) hx).1
  choose S hs hle hmem using fun b => ht.finiteImage D.hG D.hsmooth D.hmax (hw b)
  have hc : IsCompactOperator (R ∘L (discreteSpectrum F G D.hG).subtypeL) := by
    apply compact_of_finite_largeBlocks R hwo _
    · rw [show (⨆ b, W b) = sSup B from (sSup_eq_iSup' B).symm, hd]
      exact le_rfl
    · exact fun b => ⟨S b, hs b, (hle b).trans inf_le_left, hmem b⟩
    intro δ hδ
    let L := largeBlocks R W δ
    have hex (j : L) : ∃ e ∈ S j.val, ‖e‖ = 1 ∧
        ∃ c : ℂ, ‖c‖ ≤ (δ ^ 2)⁻¹ ∧ c • R (adjoint R e) = e :=
      exists_reproduced_of_largeBlock R W hδ j.property ((hle j.val).trans inf_le_left)
        (hmem j.val) (ha j.val)
    choose e he hn hrp using hex
    have hon : Orthonormal ℂ e := by
      refine ⟨hn, fun j k hjk => ?_⟩
      exact (hwo (fun h => hjk (Subtype.ext h))).inner_eq
        (hle j.val (he j)).1 (hle k.val (he k)).1
    refine finite_of_reproducedFiniteVectors hi hν hK hpos hr atlas
      (squareCompactTest D.hG t) (δ ^ 2)⁻¹ hon fun j => ?_
    refine ⟨⟨W j.val, hw j.val, hle j.val (he j)⟩, ?_⟩
    rw [integrated_squareCompactTest]
    exact hrp j
  exact hc.clm_comp (discreteSpectrum F G D.hG).orthogonalProjectionOnto

end Langlands.TraceFormula.Ordinary
