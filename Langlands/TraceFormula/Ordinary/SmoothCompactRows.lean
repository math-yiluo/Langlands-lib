import Langlands.TraceFormula.Ordinary.CompactRows
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass
import Langlands.Representation.Unitary.TemperedComponentGNS
import Langlands.Global.AdelicSmoothConvolutionApproximation

/-! # Testing compactness on smooth adelic kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Analysis.TemperedComponent Langlands.Archimedean
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}

local notation "H" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)

variable (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => ρ g x)

local notation "π₀" => boundedAction ρ hρ
local notation "T₀" => integratedOperator dg hρ (fun x => Continuous.aestronglyMeasurable (hc x))

/-- Integrated action of a smooth compact adelic test for the chosen Haar measure. -/
abbrev smoothAverage (f : CompactTest F G) : E →L[ℂ] E := (T₀) f.val f.integrable

/-- Compactness of smooth adelic test operators on a specified domain. -/
def CompactTestsOn (W : Submodule ℂ E) : Prop :=
  ∀ f : CompactTest F G, IsCompactOperator ((smoothAverage hρ hc f).comp W.subtypeL)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem isTest_of_compact (f : C_c(H, ℝ)) :
    TemperedComponent.IsTestFunction (fun g => (f g : ℂ)) := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨(Complex.continuous_ofReal.comp f.continuous).measurable, ⟨max R 0, fun g => ?_⟩,
    f.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  rw [Complex.norm_real]
  by_cases hg : g ∈ tsupport f
  · exact le_max_of_le_left (hR g hg)
  · rw [image_eq_zero_of_notMem_tsupport hg, norm_zero]
    exact le_max_right _ _

omit [CompleteSpace E] in
include hc in
private theorem joint_continuous : IsContinuousRepresentation (π₀) := by
  refine isContinuousRepresentation_of_dense (π₀) (fun g => ?_) Set.univ ?_ (fun x _ => hc x)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [norm_boundedAction, one_mul]
  · rw [Submodule.span_univ]
    exact dense_univ

/-- On a closed invariant domain the compactness of the smooth tests passes
by operator norm approximation to the compactly supported continuous averages. -/
theorem CompactTestsOn.average (hs : SmoothOfRelativeDimension d G.X.hom)
    {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (hw : ∀ g, ∀ x ∈ W, ρ g x ∈ W)
    (ha : CompactTestsOn hρ hc W) (f : C_c(H, ℝ)) (hf : Integrable f dg) :
    IsCompactOperator (((T₀) (fun g => (f g : ℂ)) hf.ofReal).comp W.subtypeL) := by
  let T := (T₀) (fun g => (f g : ℂ)) hf.ofReal
  have hj := joint_continuous hρ hc
  have ht := isTest_of_compact f
  have heq : T = testOp dg (π₀) hj _ ht := by ext x; rfl
  have hm : ∀ x ∈ W, T x ∈ W := by
    rw [heq]
    exact fun _ hx => testOp_mem (π₀) hj _ ht W hW hw hx
  have hcont : Continuous fun g => ((π₀) g).comp T := by
    rw [heq]
    exact continuous_comp_testOp (π₀) hj (norm_boundedAction hρ) _ ht
  let R := (T.comp W.subtypeL).codRestrict W fun x => hm _ x.property
  change IsCompactOperator (T.comp W.subtypeL)
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let V := {g : H | ‖((π₀) g).comp T - T‖ < ε / 2}
  have hV : V ∈ 𝓝 1 := by
    apply (isOpen_lt (hcont.sub continuous_const).norm continuous_const).mem_nhds
    change ‖((π₀) 1).comp T - T‖ < ε / 2
    rw [map_one, show (1 : E →L[ℂ] E).comp T = T from rfl, sub_self, norm_zero]
    exact half_pos hε
  obtain ⟨a, hat, has, hap, ham⟩ := exists_normalizedAdelicTestFunction hs hV
  let b : CompactTest F G := ⟨fun g => (a g : ℂ), hat⟩
  have hi : Integrable a dg := by
    simpa [b] using b.integrable.re
  let B := (T₀) b.val b.integrable
  refine ⟨(B.comp W.subtypeL).comp R, (ha b).comp_clm R, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  change ‖B (T x.val) - T x.val‖ ≤ ε / 2 * ‖x.val‖
  apply integratedIsometricAction_sub_le_of_nonnegative dg (π₀) (norm_boundedAction hρ)
    (aestronglyMeasurable_boundedAction dg hρ (fun v => (hc v).aestronglyMeasurable)) a hi hap ham
  intro g hg
  have hs' : ‖((π₀) g).comp T - T‖ < ε / 2 := has (subset_tsupport a hg)
  exact ((((π₀) g).comp T - T).le_opNorm x.val).trans
    (mul_le_mul_of_nonneg_right hs'.le (norm_nonneg _))

namespace DiscreteComponent

universe w

variable [IsAffineHom G.X.hom] (D : DiscreteComponent.{w} F G)

local notation "I₀" => D.data.induction

/-- Compact test operators on the full source spaces at zero. -/
def CompactInducingTests : Prop :=
  ∀ (i : D.data.Pair) (f : CompactTest F G),
    IsCompactOperator (smoothAverage (D.data.terms.source i.1).right.norm
      (D.data.terms.source i.1).right.continuous f)

theorem compactInducingAverages_of_tests (ha : D.CompactInducingTests) : D.CompactInducingAverages := by
  intro i
  let R := D.data.terms.source i.1
  refine CompactTestsOn.average R.right.norm R.right.continuous (I₀).hsmooth ?_ ?_ ?_
  · rw [top_inf_eq]
    exact Submodule.isClosed_topologicalClosure _
  · rw [top_inf_eq]
    exact discretePart_invariant _ R.right.norm
  · exact fun f => (ha i f).comp_clm _

theorem finiteProfiles_of_tests {Z : Fin n → smoothModel F D.data.induction.d} {J : Finset (Fin n)}
    (hZ : AdaptedFrame (I₀).hsmooth D.A.D.K Z J) (hB : HasRadiusCasimir D.data.frame Z J)
    (hr : CanonicalDiscreteTraceClass (I₀).hG) (hp : D.CompactInducingTests) (t : ℝ) :
    D.FiniteProfiles t :=
  D.finiteProfiles_of_rows hZ hB
    (mainTerm.finiteResidualRows_of_count (I₀).hG (hr.residualCount (I₀).hsmooth hZ.1))
    (D.finiteInducingRows_of_compactAverages (D.compactInducingAverages_of_tests hp) hZ.1) t

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
