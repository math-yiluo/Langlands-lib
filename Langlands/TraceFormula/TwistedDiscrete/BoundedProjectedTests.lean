import Langlands.TraceFormula.TwistedDiscrete.CompressedFrameCount
import Langlands.TraceFormula.TwistedDiscrete.HilbertSchmidtCount
import Langlands.Analysis.HilbertSchmidtAEBounds
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicTestConvolution
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Trace class from essential bounds after projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicGardingApproximation
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ
local notation "A" => canonicalL2IntegratedAction hG

/-- Every smoothed vector becomes essentially bounded after projection. There is
no invariance requirement on the subspace and no uniformity in the vector. -/
def HasBoundedProjectedTests (S : Submodule ℂ E) [CompleteSpace S] : Prop :=
  ∀ (f : CompactTest F G) (v : E), ∃ C : ℝ,
    ∀ᵐ x ∂μ, ‖S.starProjection (A f.val f.integrable v) x‖ ≤ C

variable {hG} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]

theorem HasBoundedProjectedTests.isHilbertSchmidt (h : HasBoundedProjectedTests hG S)
    (f : CompactTest F G) : IsHilbertSchmidt (S.orthogonalProjectionOnto ∘L A f.val f.integrable) := by
  let : IsFiniteMeasure μ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  have ht := isHilbertSchmidt_of_ae_bounded (S.starProjection ∘L A f.val f.integrable) (h f)
  convert isHilbertSchmidt_postcomp _ S.orthogonalProjectionOnto ht using 1
  exact ContinuousLinearMap.ext fun _ =>
    (Submodule.orthogonalProjectionOnto_starProjection_of_le (le_refl S) _).symm

include hG in
private theorem adjoint_test (f : CompactTest F G) :
    ∃ g : CompactTest F G, A g.val g.integrable = (A f.val f.integrable).adjoint := by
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
  let : (dg).IsMulRightInvariant := adelicHaarUnimodularity.2 F G hG
  let : (dg).IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dg
  let g : CompactTest F G := ⟨_, hj⟩
  exact ⟨g, integratedIsometricAction_conjInv dg (canonicalL2BoundedRightAction hG)
    (norm_canonicalL2RightAction hG)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
    f.val f.integrable g.integrable⟩

theorem HasBoundedProjectedTests.isHilbertSchmidt_restrict (h : HasBoundedProjectedTests hG S)
    (f : CompactTest F G) : IsHilbertSchmidt (A f.val f.integrable ∘L S.subtypeL) := by
  obtain ⟨g, hg⟩ := adjoint_test (hG := hG) f
  have ht := isHilbertSchmidt_adjoint _ (h.isHilbertSchmidt g)
  rw [hg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    Submodule.adjoint_orthogonalProjectionOnto] at ht
  exact ht

private theorem traceClass_sum (S : Submodule ℂ E) [CompleteSpace S] {Idx : Type}
    (s : Finset Idx) (w : Idx → H → ℂ)
    (h : ∀ j, ∃ hi : Integrable (w j) dg,
      IsTraceClass (S.orthogonalProjectionOnto ∘L A (w j) hi ∘L S.subtypeL)) :
    ∃ hi : Integrable (∑ j ∈ s, w j) dg, IsTraceClass
      (S.orthogonalProjectionOnto ∘L A (∑ j ∈ s, w j) hi ∘L S.subtypeL) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨integrable_zero H ℂ dg, ?_⟩
    erw [canonicalL2IntegratedAction, integratedIsometricAction_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    exact isTraceClass_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨hi, ht⟩ := h a
    obtain ⟨hi', ht'⟩ := ih
    refine ⟨hi.add hi', ?_⟩
    erw [canonicalL2IntegratedAction, integratedIsometricAction_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add]
    exact isTraceClass_add _ _ ht ht'
    · exact hi
    · exact hi'

/-- Smooth tests compressed to the subspace are trace class by adelic
Dixmier–Malliavin and the product theorem for Hilbert–Schmidt operators. -/
theorem HasBoundedProjectedTests.traceClassCompressions (h : HasBoundedProjectedTests hG S) :
    HasTraceClassCompressions hG S := by
  intro f
  obtain ⟨m, φ, ψ, hφψ, hsum⟩ := f.property.exists_eq_sum_convolution hG
  let w (j : Fin m) := fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂dg
  have hpiece (j : Fin m) : ∃ hi : Integrable (w j) dg,
      IsTraceClass (S.orthogonalProjectionOnto ∘L A (w j) hi ∘L S.subtypeL) := by
    let a : CompactTest F G := ⟨φ j, (hφψ j).1⟩
    let b : CompactTest F G := ⟨ψ j, (hφψ j).2⟩
    obtain ⟨hi, he⟩ := integratedActionConvolution H E dg (canonicalL2BoundedRightAction hG)
      (norm_canonicalL2RightAction hG)
      (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
      a.val b.val a.integrable b.integrable
    refine ⟨hi, ?_⟩
    unfold w canonicalL2IntegratedAction
    rw [he]
    have hprod := hilbertSchmidtProductTraceClass _ _ _ _ (h.isHilbertSchmidt_restrict b)
      (h.isHilbertSchmidt a)
    exact hprod
  obtain ⟨hi, ht⟩ := traceClass_sum S Finset.univ w hpiece
  have hf : f.val = ∑ j, w j := by funext g; simpa only [Finset.sum_apply] using hsum g
  convert ht using 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [testCompression, ContinuousLinearMap.comp_apply, integratedOperator_apply,
    canonicalL2IntegratedAction_apply, hf]
  rfl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
