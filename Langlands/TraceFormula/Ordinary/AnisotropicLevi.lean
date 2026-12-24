import Langlands.TraceFormula.Ordinary.CocharacterFrame
import Langlands.TraceFormula.CanonicalCompactL2Decomposition
import Langlands.TraceFormula.TwistedDiscrete.FiniteResidualTrace
import Langlands.TraceFormula.TwistedDiscrete.InducedHilbertSchmidt
import Langlands.Analysis.HilbertSchmidtCompactProof
import Langlands.GroupScheme.Dynamic.ImproperParabolic
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement
import Langlands.GroupScheme.Rational.ParabolicFunctorCocharacter
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Inducing spaces for Levi groups anisotropic modulo centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactIwasawa
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

universe w

variable {F : Type} [Field F] [NumberField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

section Spectrum

variable (hG : IsConnectedReductive G)

local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
include hG in
theorem noProperParabolic_of_central (hc : ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
    IsCentral χ) : IsEmpty (ProperRationalParabolic G) := by
  refine ⟨fun P => P.2 ?_⟩
  obtain ⟨χ, hχ⟩ := P.1.property.exists_dynamicCocharacter parabolicDynamic hG
  rw [← hχ]
  exact Dynamic.parabolic_eq_top_of_centralizer χ
    ((isCentral_iff_dynamicCentralizer_eq_top χ).mp (hc χ))

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
include hG in
theorem noProperParabolic_of_torus (ht : IsTorus G) : IsEmpty (ProperRationalParabolic G) := by
  let := ht.isCommMonObj
  apply noProperParabolic_of_central hG
  intro χ T x T' a y
  exact mul_comm _ _

theorem cusp_eq_top_of_noProperParabolic (hp : IsEmpty (ProperRationalParabolic G)) :
    (Cusp) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  rw [mem_canonicalFullAEL2CuspidalSubmodule]
  exact fun P => hp.elim P

theorem discreteSpectrum_eq_top_of_noProperParabolic (hp : IsEmpty (ProperRationalParabolic G)) :
    discreteSpectrum F G hG = ⊤ := by
  apply eq_top_iff.mpr
  exact (cusp_eq_top_of_noProperParabolic hG hp).symm.le.trans (cuspidal_le_discretePart hG)

theorem canonicalTraceClass_of_noProperParabolic (hp : IsEmpty (ProperRationalParabolic G)) :
    CanonicalDiscreteTraceClass hG := by
  apply HasFiniteLevelResidual.canonicalTraceClass
  intro U _
  refine ⟨⊥, inferInstance, ?_⟩
  simp [cusp_eq_top_of_noProperParabolic hG hp]

theorem discreteSpectrum_eq_top_of_compact (hc : CompactSpace (CanonicalQuotient F G)) :
    discreteSpectrum F G hG = ⊤ := by
  obtain ⟨A, hA, ht, -⟩ := canonicalCompactL2Decomposition hG hc
  have hs (P : A) : P.val ≤ discretePart π₀ := by
    obtain ⟨hne, hcl, hi, hir⟩ := hA P.val P.property
    exact le_discretePart π₀ ⟨hcl, hne, hi, hir⟩
  refine eq_top_iff.mpr fun y _ => ?_
  have hy := ht.hasSum_linearIsometryEquiv_symm (ht.linearIsometryEquiv y)
  rw [LinearIsometryEquiv.symm_apply_apply] at hy
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hy ?_
  exact Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun P _ => hs P (ht.linearIsometryEquiv y P).property

end Spectrum

variable [IsAffineHom G.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {I : InductionData F G} (X : InducingParabolic I M)
  {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}

local notation "red" => X.r.isCompatible.levi.isConnectedReductive

/-- The entire canonical Levi space is discrete in the absence of proper
rational parabolics. Hence the compact-picture sections are discrete. -/
theorem inducingTests_of_noProperParabolic (hρ : X.IsRightAction ρ)
    (hp : IsEmpty (ProperRationalParabolic M)) : HasHilbertSchmidtTests ρ := by
  refine X.hasHilbertSchmidtTests_of_sections hρ (canonicalTraceClass_of_noProperParabolic red hp) ?_
  intro φ hφ k
  rw [discreteSpectrum_eq_top_of_noProperParabolic red hp]
  exact Submodule.mem_top

theorem inducingTests_of_compact (hρ : X.IsRightAction ρ)
    (hc : CompactSpace (CanonicalQuotient F M)) : HasHilbertSchmidtTests ρ := by
  refine X.hasHilbertSchmidtTests_of_sections hρ canonicalDiscreteTraceClass_of_compact ?_
  intro φ hφ k
  rw [discreteSpectrum_eq_top_of_compact red hc]
  exact Submodule.mem_top

omit [IsAffineHom G.X.hom] in
theorem compact_smoothAverage_of_hilbertSchmidt {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {π : Representation ℂ (AdelicGroupPoints F G) E}
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)
    (h : HasHilbertSchmidtTests π) (f : CompactTest F G) :
    IsCompactOperator (smoothAverage hn hc f) := by
  obtain ⟨T, hT, he⟩ := h f
  have heq : smoothAverage hn hc f = T := by
    apply ContinuousLinearMap.ext
    intro y
    rw [he, smoothAverage, integratedOperator_apply]
  rw [heq]
  exact hilbertSchmidtCompact _ _ T hT

namespace DiscreteComponent

variable (D : DiscreteComponent.{w} F G)

/-- Every Levi contributing a proper regular Weyl class is anisotropic
modulo its centre, expressed by absence of proper rational parabolics. -/
def HasAnisotropicLevis : Prop :=
  ∀ i : D.data.Pair, IsEmpty (ProperRationalParabolic (D.data.geometry.M i.1))

theorem hasAnisotropicLevis_of_tori (ht : ∀ i : D.data.Pair, IsTorus (D.data.geometry.M i.1)) :
    D.HasAnisotropicLevis :=
  fun i => noProperParabolic_of_torus (D.data.geometry.P i.1).r.isCompatible.levi.isConnectedReductive
    (ht i)

theorem compactInducingTests_of_hilbertSchmidt
    (h : ∀ i : D.data.Pair, HasHilbertSchmidtTests (D.data.terms.source i.1).ρ) :
    D.CompactInducingTests :=
  fun i => compact_smoothAverage_of_hilbertSchmidt _ _ (h i)

theorem compactInducingTests_of_anisotropic (hp : D.HasAnisotropicLevis) :
    D.CompactInducingTests :=
  D.compactInducingTests_of_hilbertSchmidt fun i =>
    inducingTests_of_noProperParabolic _ (D.data.terms.source i.1).right (hp i)

theorem compactInducingTests_of_compact
    (hc : ∀ i : D.data.Pair, CompactSpace (CanonicalQuotient F (D.data.geometry.M i.1))) :
    D.CompactInducingTests :=
  D.compactInducingTests_of_hilbertSchmidt fun i =>
    inducingTests_of_compact _ (D.data.terms.source i.1).right (hc i)

theorem finiteProfiles_of_anisotropicLevis (hC : HasCocharacterBasis D.data.frame)
    (hK : IsMaximalCompact D.A.D.K) (hr : CanonicalDiscreteTraceClass D.data.induction.hG)
    (hp : D.HasAnisotropicLevis) (t : ℝ) : D.FiniteProfiles t :=
  D.finiteProfiles_of_cocharacters hC hK hr (D.compactInducingTests_of_anisotropic hp) t

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
