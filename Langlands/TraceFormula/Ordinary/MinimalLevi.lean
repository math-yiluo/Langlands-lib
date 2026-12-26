import Langlands.TraceFormula.Ordinary.AnisotropicLevi
import Langlands.TraceFormula.Ordinary.FiniteTerm
import Langlands.GroupScheme.Rational.MinimalParabolicCompatibleRefinement
import Langlands.GroupScheme.Rational.CentralMaximalSplitParabolic
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.StandardParabolicEndpointsProof
import Langlands.GroupScheme.Rational.MaximalLeviDynamicReduction
import Langlands.GroupScheme.Rational.FullParabolicLevi
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Minimal parabolics and individual proper terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactIwasawa
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

universe w

/-- At most one simple relative root for each rational maximal split torus
and each choice of a generic cocharacter. -/
def HasAtMostOneSimpleRoot {F : Type} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν : cocharacterLattice T,
      IsGenericCocharacter i ν → (simpleRelativeRoots i ν).Subsingleton

variable {F : Type} [Field F] [NumberField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

section Minimal

variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {I : InductionData F G} (X : InducingParabolic I M)

theorem noProperParabolic_of_minimal (hp : IsMinimalParabolicSubgroup X.p) :
    IsEmpty (ProperRationalParabolic M) := by
  have hl := X.r.isCompatible.levi
  have ha := X.r.isCompatible.splitComponent
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F G I.hG X.P X.p hp.1.isClosedSubgroup).mp hp.1
  have hmax := hl.isMaximalSplitTorus_splitComponent_of_dynamicMinimalParabolic I.hG hp χ
    ⟨Over.mono_of_mono_left _, hχ⟩ ha
  have hM : IsMaximalSplitTorus X.a := IsMaximalSplitTorus.of_comp
    (hl.isClosedSubgroup.comp hp.1.isClosedSubgroup) hmax
  exact noProperParabolic_of_central hl.isConnectedReductive
    (hM.isCentral_cocharacter ha.isCentralSplitTorus.isCentral hl.isConnectedReductive)

theorem levi_range_ne_top
    (h : parabolicLeviRationalImage F X.p X.l ≠ AdelicGroupPoints.rationalSubgroup F G) :
    SubgroupFunctor.range (X.l ≫ X.p) ≠ ⊤ := by
  intro he
  apply h
  change rationalImage F (X.l ≫ X.p) = _
  rw [rationalImage_eq_of_range_eq _ (𝟙 G) (he.trans (SubgroupFunctor.range_id G).symm)]
  refine le_antisymm (rationalImage_le_rationalSubgroup _) ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨x, ?_⟩
  change rational F G x ≫ 𝟙 G.X = rational F G x
  exact Category.comp_id _

theorem parabolic_range_ne_top
    (h : parabolicLeviRationalImage F X.p X.l ≠ AdelicGroupPoints.rationalSubgroup F G) :
    SubgroupFunctor.range X.p ≠ ⊤ := by
  intro he
  have : IsIso X.p := isIso_of_full_range X.p (Over.mono_of_mono_left _) he
  have : IsIso X.l := X.r.isCompatible.levi.isIso_of_isIso_parabolic (p := X.p) I.hG
  exact levi_range_ne_top X h (full_range_of_isIso _)

theorem minimal_of_oneSimpleRoot (hr : HasAtMostOneSimpleRoot G)
    (h : parabolicLeviRationalImage F X.p X.l ≠ AdelicGroupPoints.rationalSubgroup F G) :
    IsMinimalParabolicSubgroup X.p := by
  let r := X.r
  have ht := r.isCompatible.maximalSplit
  have hs := hr _ _ ht _ r.isCompatible.generic
  obtain ⟨hmin, -, -, hfull, -⟩ :=
    standardParabolicEndpoints F G I.hG _ _ ht _ r.isCompatible.generic
  have hj : r.data.J = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro α hα
    have hj : r.data.J = simpleRelativeRoots r.data.i r.data.ν := by
      refine Set.Subset.antisymm r.isCompatible.subset_simpleRoots fun β hβ => ?_
      exact (hs (r.isCompatible.subset_simpleRoots hα) hβ) ▸ hα
    apply levi_range_ne_top X h
    exact r.isCompatible.levi_eq.trans (hj.symm ▸ hfull)
  have hm : IsMinimalParabolicFunctor (SubgroupFunctor.range X.p) := by
    rw [r.isCompatible.parabolic_eq, hj, hmin]
    exact r.isCompatible.minimal
  exact ⟨r.isCompatible.parabolic, fun Q q hq hle => hm.2 _ ⟨Q, q, hq, rfl⟩ hle⟩

end Minimal

namespace DiscreteComponent

attribute [local instance] haar

variable (D : DiscreteComponent.{w} F G)

local notation "I₀" => D.data.induction

theorem minimal_of_rank (hr : HasAtMostOneSimpleRoot G) (l : D.data.Index) :
    IsMinimalParabolicSubgroup (D.data.geometry.P l).p :=
  minimal_of_oneSimpleRoot _ hr (D.data.parabolics.proper l)

theorem hasAnisotropicLevis_of_rank (hr : HasAtMostOneSimpleRoot G) :
    D.HasAnisotropicLevis :=
  fun i => noProperParabolic_of_minimal _ (D.minimal_of_rank hr i.1)

theorem isEmptyIndex_of_noProperParabolic (hp : IsEmpty (ProperRationalParabolic G)) :
    IsEmpty D.data.Index := by
  refine ⟨fun l => hp.elim ?_⟩
  let X := D.data.geometry.P l
  exact ⟨⟨_, X.P, X.p, X.r.isCompatible.parabolic, rfl⟩,
    parabolic_range_ne_top X (D.data.parabolics.proper l)⟩

theorem finiteProfiles_of_noProperParabolic (hC : HasCocharacterBasis D.data.frame)
    (hK : IsMaximalCompact D.A.D.K) (hp : IsEmpty (ProperRationalParabolic G)) (t : ℝ) :
    D.FiniteProfiles t :=
  D.finiteProfiles_of_anisotropicLevis hC hK (canonicalTraceClass_of_noProperParabolic (I₀).hG hp)
    (fun i => (D.isEmptyIndex_of_noProperParabolic hp).elim i.1) t

variable (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)

include hC hK in
theorem proper_finiteProfiles_of_hilbertSchmidt (i : D.data.Pair)
    (h : HasHilbertSchmidtTests (D.data.terms.source i.1).ρ) (t : ℝ) :
    (D.data.terms.properTerm i).FiniteProfiles (I₀).hG (D.data.atRadius t) D.A.D := by
  obtain ⟨_, Y, _, hY, hB⟩ := hC.exists_adapted (I₀).hG hK
  let R := D.data.terms.source i.1
  have ha : CompactAveragesOn R.right.norm R.right.continuous ⊤ := by
    refine CompactTestsOn.average R.right.norm R.right.continuous (I₀).hsmooth ?_ ?_ ?_
    · rw [top_inf_eq]
      exact Submodule.isClosed_topologicalClosure _
    · rw [top_inf_eq]
      exact discretePart_invariant _ R.right.norm
    · exact fun f => (compact_smoothAverage_of_hilbertSchmidt R.right.norm R.right.continuous h f).comp_clm _
  have hf : ∀ U : OpenSubgroup (FiniteAdelicGroupPoints F G),
      IsCompact (U : Set (FiniteAdelicGroupPoints F G)) → ∀ L : ℝ, 1 ≤ L →
      FiniteDimensional ℂ (boundedRows (I₀).hsmooth (normOneTangent (I₀).hsmooth (I₀).hG ∘ Y)
        R.ρ U L) := by
    intro U hU L hL
    rw [← boundedRowsOn_top]
    exact boundedRowsOn_finite_of_compactAverages (I₀).hG R.right.norm
      (normOneInduced_projection R) R.right.continuous isClosed_univ ha
      (hasFrameKernels_of_span (I₀).hsmooth hY.1 hU) hL
  refine (D.data.terms.properTerm i).finiteProfiles_of_boundedRows (I₀).hG D.A.D D.data.frame t
    R.ρ R.right.norm ?_ hY hB hf
  intro g x
  exact (D.data.terms.action i _ x).trans (normOneInduced_projection R g x)

include hC hK in
theorem proper_finiteProfiles_of_minimal (i : D.data.Pair)
    (hp : IsMinimalParabolicSubgroup (D.data.geometry.P i.1).p) (t : ℝ) :
    (D.data.terms.properTerm i).FiniteProfiles (I₀).hG (D.data.atRadius t) D.A.D :=
  D.proper_finiteProfiles_of_hilbertSchmidt hC hK i
    (inducingTests_of_noProperParabolic _ (D.data.terms.source i.1).right
      (noProperParabolic_of_minimal _ hp)) t

/-- The coefficient-weighted linear form for a single proper regular class. -/
def minimalTermAt (hC : HasCocharacterBasis D.data.frame) (hK : IsMaximalCompact D.A.D.K)
    (i : D.data.Pair) (hp : IsMinimalParabolicSubgroup (D.data.geometry.P i.1).p)
    (t : ℝ) (L : D.A.Level) : L.space →ₗ[ℂ] ℂ :=
  (D.data.family.weight (some i)) • D.termAt t (some i)
    (D.proper_finiteProfiles_of_minimal hC hK i hp t) L

theorem minimalTermAt_spherical (i : D.data.Pair)
    (hp : IsMinimalParabolicSubgroup (D.data.geometry.P i.1).p)
    (t : ℝ) (L : D.A.Level) (f : L.space) :
    HasSum (fun π : {π : D.termSupport t (some i) // L.Unramified π.val} =>
      D.data.family.weight (some i) * ((D.data.family.term (some i)).coefficient π.val *
        π.val.val.character D.dg (L.lift f).val)) (D.minimalTermAt hC hK i hp t L f) :=
  (D.termAt_spherical t (some i) (D.proper_finiteProfiles_of_minimal hC hK i hp t) L f).mul_left _

end DiscreteComponent

end Langlands.TraceFormula.Ordinary
