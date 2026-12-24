import Langlands.TraceFormula.Ordinary.ProperRows
import Langlands.TraceFormula.TwistedDiscrete.FrameKernels
import Langlands.Global.CompactQuotientFixedLevelFinitenessProof

/-! # Local eigenrow finiteness from compact adelic averages -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem finite_of_close_on_subspace [CompleteSpace E] {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) {T : E →L[ℂ] E} (hT : IsCompactOperator (T.comp W.subtypeL))
    {A : Type} {e : A → E} (he : Orthonormal ℂ e) (hw : ∀ i, e i ∈ W)
    (ha : ∀ i, ‖T (e i) - e i‖ ≤ 1 / 4) : Finite A := by
  have : CompleteSpace W := hW.completeSpace_coe
  have h : IsCompactOperator ((T.comp W.subtypeL).comp W.orthogonalProjectionOnto) :=
    hT.comp_clm W.orthogonalProjectionOnto
  apply finite_of_isCompactOperator_orthonormal h he (show (0 : ℝ) < 3 / 4 by norm_num)
  intro i
  change 3 / 4 ≤ ‖T (W.starProjection (e i))‖
  rw [W.starProjection_eq_self_iff.mpr (hw i)]
  have hb := norm_sub_norm_le (e i) (T (e i))
  rw [he.1 i, norm_sub_rev] at hb
  linarith [ha i]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {Y : Fin n → smoothModel F d}
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)

variable (hG : IsConnectedReductive G) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hp : ∀ g x, ρ (normOneEnd hG g) x = ρ g x)

local notation "X₀" => normOneTangent hs hG ∘ Y

include hρ hp in
/-- A bound for any isometric representation trivial along the split directions. -/
theorem frameBall_displacement {x : E} {s : ℂ} {L δ : ℝ} (hx : ‖x‖ = 1) (hsL : ‖s‖ ≤ L)
    (he : x ∈ discreteEigenblock hs X₀ ρ U s) {g : H} (hg : g ∈ frameBall hs Y U δ) :
    ‖ρ g x - x‖ ≤ Real.sqrt L * δ := by
  obtain ⟨c, hc, l, hl, k, hk, rfl⟩ := hg
  have heig : SmoothEigenrow hs X₀ ρ x s := he.2
  have hb (p : Fin n × ℝ) : ‖ρ (ofInfinite F G (c p.1 p.2)) x - x‖ ≤ Real.sqrt L * |p.2| := by
    have hproj (a : InfiniteAdelicGroupPoints F G) :
        normOneEnd hG (ofInfinite F G a) = ofInfinite F G (normOneInf hG a) :=
      (normOneInf_smooth hs hG).2 a
    rw [← hp _ x, hproj]
    exact heig.displacement hρ hx hsL (i := p.1) ((hc p.1).project hG) p.2
  rw [map_mul, Module.End.mul_apply, he.1.2 k hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg L))
  clear hl
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, Module.End.one_apply,
      sub_self, norm_zero, mul_zero, le_refl]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons, mul_add]
    exact (norm_move_mul_le hρ x _ _).trans (add_le_add (hb p) ih)

variable [CompleteSpace E] (hc : ∀ x, Continuous fun g => ρ g x)

/-- Real compactly supported averages restricted to the part of the discrete
spectrum in `S` are compact as operators into the ambient Hilbert space. -/
def CompactAveragesOn (S : Submodule ℂ E) : Prop :=
  ∀ f : C_c(H, ℝ), ∀ hf : Integrable f dg,
    IsCompactOperator ((integratedOperator dg hρ (fun x => (hc x).aestronglyMeasurable)
      (fun g => (f g : ℂ)) hf.ofReal).comp (S ⊓ discretePart ρ).subtypeL)

include hp in
theorem boundedRowsOn_finite_of_compactAverages {S : Submodule ℂ E} (hS : IsClosed (S : Set E))
    (ha : CompactAveragesOn hρ hc S) (hk : HasFrameKernels hs Y U) {L : ℝ} (hL : 1 ≤ L) :
    FiniteDimensional ℂ (boundedRowsOn hs X₀ ρ U S L) := by
  obtain ⟨_, -, _, -, _, h⟩ := hk
  obtain ⟨δ, hδ, f, hf, hm, hsupp, -, -⟩ := h L hL
  have hi : Integrable f dg := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hD : IsClosed (discretePart ρ : Set E) := Submodule.isClosed_topologicalClosure _
  apply boundedRowsOn_finite hρ
  intro A e he hw heig
  refine finite_of_close_on_subspace (W := S ⊓ discretePart ρ) (hS.inter hD) (ha f hi) he ?_ ?_
  · intro i
    obtain ⟨s, -, hs⟩ := heig i
    exact ⟨hw i, hs.1.1⟩
  · intro i
    obtain ⟨s, hsL, hrow⟩ := heig i
    refine le_trans ?_ hδ
    apply integratedIsometricAction_sub_le_of_nonnegative dg (boundedAction ρ hρ)
      (norm_boundedAction hρ) (aestronglyMeasurable_boundedAction dg hρ
        (fun x => (hc x).aestronglyMeasurable)) f hi hf hm
    intro g hg
    rw [boundedAction_apply]
    exact frameBall_displacement hG hρ hp (he.1 i) hsL hrow (hsupp hg)

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus

namespace mainTerm

/-- Compactness of averages on the residual part of the canonical representation. -/
def CompactResidualAverages : Prop :=
  CompactAveragesOn (norm_canonicalL2RightAction hG) (continuous_canonicalL2RightAction_orbit hG)
    (canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG)ᗮ

theorem finiteResidualRows_of_compactAverages (ha : CompactResidualAverages hG)
    (hY : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range Y) = ⊤) : FiniteResidualRows hG hs Y := by
  intro U hU L hL
  exact boundedRowsOn_finite_of_compactAverages hG (norm_canonicalL2RightAction hG)
    (canonical_action_projection hG) (continuous_canonicalL2RightAction_orbit hG)
    (Submodule.isClosed_orthogonal _) ha (hasFrameKernels_of_span hs hY hU) hL

end mainTerm

namespace DiscreteComponent

universe w

variable [IsAffineHom G.X.hom] (D : DiscreteComponent.{w} F G)

local notation "I₀" => D.data.induction

/-- Compactness on the discrete part of each relevant source action. -/
def CompactInducingAverages : Prop :=
  ∀ i : D.data.Pair, CompactAveragesOn (D.data.terms.source i.1).right.norm
    (D.data.terms.source i.1).right.continuous ⊤

variable {Z : Fin n → smoothModel F D.data.induction.d} {J : Finset (Fin n)}

theorem finiteInducingRows_of_compactAverages (ha : D.CompactInducingAverages)
    (hZ : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range Z) = ⊤) : D.FiniteInducingRows Z := by
  intro i U hU L hL
  rw [← boundedRowsOn_top]
  exact boundedRowsOn_finite_of_compactAverages (I₀).hG (D.data.terms.source i.1).right.norm
    (normOneInduced_projection (D.data.terms.source i.1)) (D.data.terms.source i.1).right.continuous
    isClosed_univ (ha i) (hasFrameKernels_of_span (I₀).hsmooth hZ hU) hL

theorem finiteProfiles_of_compactAverages (hZ : AdaptedFrame (I₀).hsmooth D.A.D.K Z J)
    (hB : HasRadiusCasimir D.data.frame Z J) (hr : mainTerm.CompactResidualAverages (I₀).hG)
    (hp : D.CompactInducingAverages) (t : ℝ) : D.FiniteProfiles t :=
  D.finiteProfiles_of_rows hZ hB (mainTerm.finiteResidualRows_of_compactAverages (I₀).hG hr hZ.1)
    (D.finiteInducingRows_of_compactAverages hp hZ.1) t

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
