import Langlands.TraceFormula.TwistedDiscrete.LowRankProperLevi
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.GroupScheme.Rational.ParabolicRootPresentationAmbientTransport

/-! # Induction on relative semisimple rank for the discrete trace estimate -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G} {l : M ⟶ P}

/-- The only geometric condition in the rank-one branch, over the fixed field. -/
def RankOneGradientFrames (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom] (fam : StandardParabolicFamily F M),
    (simpleRelativeRoots fam.i fam.ν).ncard = 1 → HasMinimalGradientFrames fam

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- On the original Levi group one may choose a standard family of strictly lower
rank by transporting the intrinsic torus of a proper standard Levi. -/
theorem exists_lowerRank_family [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom M.X.hom] (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hproper : parabolicLeviRationalImage F p l ≠ rationalSubgroup F G) :
    ∃ fam' : StandardParabolicFamily F M,
      (simpleRelativeRoots fam'.i fam'.ν).ncard < (simpleRelativeRoots fam.i fam.ν).ncard := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_proper_standardLevi_iso fam hp hl hproper
  let : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
  obtain ⟨ht, hν, hΔ, -⟩ := fam.intrinsicStandardRootData Q
  let t := fam.torus Q ≫ e.hom
  have hm : IsMaximalSplitTorus t := ht.comp_iso e
  have hg : IsGenericCocharacter t fam.ν :=
    (isGenericCocharacter_comp_ambientIso_iff _ _ e).mpr hν
  refine ⟨StandardParabolicFamily.ofMaximalSplitTorus hl.isConnectedReductive t hm fam.ν hg, ?_⟩
  change (simpleRelativeRoots (fam.torus Q ≫ e.hom) fam.ν).ncard < _
  rw [simpleRelativeRoots_comp_ambientIso, hΔ]
  exact Set.ncard_lt_ncard ⟨Q.property, fun h => hQ (Subtype.ext (Set.Subset.antisymm Q.property h))⟩
    (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν)

variable (hs : InducedFormSmoothStatement) (ha : HeightSectionAutomorphyStatement)
  (hg : RankOneGradientFrames F)

include hs ha hg in
/-- Apply the rank-one reduction starting with an arbitrary standard family. -/
theorem canonicalTraceClass_of_rank_le_one
    (hr : (simpleRelativeRoots fam.i fam.ν).ncard ≤ 1) :
    CanonicalDiscreteTraceClass fam.connectedReductive := by
  let : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  have hf := fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  have hsub : (simpleRelativeRoots fam.i fam.ν).Subsingleton := by
    let : Finite (simpleRelativeRoots fam.i fam.ν) := hf.to_subtype
    exact Set.ncard_le_one_iff_subsingleton.mp hr
  apply canonicalTraceClass_of_subsingleton fam.connectedReductive fam.maximalSplit fam.generic
    hs ha hsub
  rintro ⟨α, hα⟩
  apply hg
  exact Set.ncard_eq_one.mpr ⟨α, hsub.eq_singleton_of_mem hα⟩

include hs ha hg in
/-- The rank-one calculation suffices for every proper term through rank two. -/
theorem properLeviTraceClass_of_rank_le_two (hr : (simpleRelativeRoots fam.i fam.ν).ncard ≤ 2) :
    ProperLeviTraceClass F G := by
  intro P M _ _ p l hp hl hproper
  let := hl.isConnectedReductive.isAffineHom
  obtain ⟨fam', hlt⟩ := exists_lowerRank_family fam hp hl hproper
  exact canonicalTraceClass_of_rank_le_one fam' hs ha hg (by omega)

include hs ha hg in
/-- Strong induction reduces the general discrete trace estimate to the step in
rank at least two with the estimates for all proper inducing groups available. -/
theorem canonicalTraceClass_induction
    (step : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
      [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom] (f : StandardParabolicFamily F H),
      2 ≤ (simpleRelativeRoots f.i f.ν).ncard → ProperLeviTraceClass F H →
        CanonicalDiscreteTraceClass f.connectedReductive) :
    CanonicalDiscreteTraceClass fam.connectedReductive := by
  generalize hn : (simpleRelativeRoots fam.i fam.ν).ncard = n
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hr : (simpleRelativeRoots fam.i fam.ν).ncard ≤ 1
    · exact canonicalTraceClass_of_rank_le_one fam hs ha hg hr
    apply step fam (by omega)
    intro P M _ _ p l hp hl hproper
    let := hl.isConnectedReductive.isAffineHom
    obtain ⟨fam', hlt⟩ := exists_lowerRank_family fam hp hl hproper
    exact ih _ (hlt.trans_eq hn) fam' rfl

/-- On the full normalized inducing space at zero the ordinary Levi estimate yields
Hilbert–Schmidt tests, a counted spectrum and trace-class convolution. -/
theorem ProperLeviTraceClass.induced (ht : ProperLeviTraceClass F G)
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {D : InductionData F G}
    (X : InducingParabolic D M)
    (hproper : parabolicLeviRationalImage F X.p X.l ≠ rationalSubgroup F G)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space} (hρ : X.IsRightAction ρ) :
    HasHilbertSchmidtTests ρ ∧ Nonempty (CountedDiscreteSpectrum D.hsmooth ρ) ∧
      ∀ f : CompactTest F G, ∃ T : X.Space →L[ℂ] X.Space, IsTraceClass T ∧
        ∀ y, T y = ∫ g, f.val g • ρ g y ∂Measure.haar :=
  InducingParabolic.inducingTrace X hρ (ht X.r.isCompatible.parabolic X.r.isCompatible.levi hproper)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
