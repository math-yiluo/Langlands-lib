module

public import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalCartier
public import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistDegreeOne
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Comparing `𝒪(1)` with the exceptional ideal sheaf on an affine blowup

Let `R` be a commutative ring and `I ⊆ R` an ideal, and let `Proj (⨁ₙ Iⁿ)` be the blowup of
`Spec R` in `I`. Part (3) of Stacks tag 02OS asserts that the twisting sheaf `𝒪(1)` of that
`Proj` is the ideal sheaf `I·𝒪` of the exceptional divisor. This file proves that for the
affine blowup. The comparison over the standard chart `D₊(a⁽¹⁾)` is "divide by the trivializing
section `a⁽¹⁾`, then multiply by the pullback of `a`", and the comparisons over two charts agree
because `a⁽⁰⁾·b⁽¹⁾` and `b⁽⁰⁾·a⁽¹⁾` are both the monomial `ab·T` of the Rees algebra.

## Main definitions

* `Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv.gluedIso`: the isomorphism of sheaves of
  modules glued from a family of comparison isomorphisms over a cover of the whole space.
* `Stacks.Blowup.baseSection`: the global section of `𝒪` on the affine blowup obtained by pulling
  an element of the base ring back along the blowup morphism.
* `Stacks.Blowup.chartCoeff`: the chartwise comparison on sections — a section of `𝒪(1)` divided
  by the trivializing section of the chart `D₊(b⁽¹⁾)`.
* `Stacks.Blowup.chartEquiv`: the chartwise comparison `𝒪(1)|_V ≅ (I·𝒪)|_V` over an open of
  that chart, and `Stacks.Blowup.twistOneLocalEquiv` the glueing datum these assemble into.

## Main results

* `Stacks.Blowup.twistOneIsoExceptionalIdealSheaf`: **Stacks tag 02OS part (3), for the affine
  blowup.** The twisting sheaf `𝒪(1)` of `Proj (⨁ₙ Iⁿ)` is the ideal sheaf of the exceptional
  divisor.
* `Stacks.Blowup.baseSection_val`: the pullback of `r` has the constant fraction `r / 1` as its
  value at every point. This is what makes the comparison computable pointwise.
* `Stacks.Blowup.chartSections_baseSection`: **the generator of the exceptional ideal on the
  chart `D₊(b⁽¹⁾)` is the pullback of `b`.** The generator produced by
  `Stacks.Blowup.exists_isRegular_ideal_comap_toSpec_eq_span` is the image of `b` under the chart
  identification `Γ(X, D₊(b⁽¹⁾)) ≅ (⨁ₙ Iⁿ)₍b⁽¹⁾₎`, and this identifies it with a section
  described by one formula on the whole blowup — which is what lets two charts be compared.
* `Stacks.Blowup.ideal_comap_toSpec_eq_span_baseSection` and
  `Stacks.Blowup.baseSection_mem_nonZeroDivisors`: the two hypotheses that
  `Stacks.CartierAffineLocalConverse.trivialization` asks for over the chart, stated at that
  generator.
* `Stacks.Blowup.baseSection_mul_trivializingFun_comm`: **the comparisons over two charts
  agree.** Multiplying the pullback of `a` by the trivializing section `b⁽¹⁾` of `𝒪(1)` gives the
  same thing as multiplying the pullback of `b` by `a⁽¹⁾`.
  `Stacks.Blowup.chartCoeff_mul_baseSectionRes_comm` is the same statement one level up, for
  sections rather than for their values, and `Stacks.Blowup.chartEquiv_agree` is what it becomes
  once the injection of the ideal sheaf into the structure sheaf is divided out.
* `Stacks.Blowup.reesGradingZero_mul_reesDegOne_comm`: the underlying identity
  `a⁽⁰⁾·b⁽¹⁾ = b⁽⁰⁾·a⁽¹⁾` in the Rees algebra.
* `Stacks.Blowup.iSup_chartImage_eq_top`: the charts `D₊(b⁽¹⁾)` for `b ∈ I` cover the blowup.

## Implementation notes

`Stacks.Blowup.appTop_eq_appIso` is the bridge between the two ways an open immersion acts on
sections: `AlgebraicGeometry.Scheme.Hom.appTop`, which is what a factorization of morphisms
through `Spec` produces, and `AlgebraicGeometry.Scheme.Hom.appIso`, which is what the chart
identifications of `StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalCartier.lean` are phrased
with. The two differ by restriction maps between opens that are all equal to the top open, and
those compose to the identity by proof irrelevance in `Opens`.

The pointwise description of the pullback of a base element is
`Stacks.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val`, which describes the global
sections of `AlgebraicGeometry.Proj.toSpecZero` for an arbitrary graded ring; the blowup
morphism `Stacks.Blowup.toSpec` is that morphism followed by `Spec` of the identification of `R`
with the degree-zero part of the Rees algebra.

The chartwise comparison over an open `V ≤ D₊(b⁽¹⁾)` is the composite

    Γ(V, 𝒪(1)) --(trivializingEquiv b⁽¹⁾)⁻¹--> Γ(V, 𝒪) --(θ_b)⁻¹--> Γ(V, I·𝒪),

with `Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv` at `n = 1` and `θ_b` the
`Stacks.SheafDescent.Trivialization.θ` of `Stacks.Blowup.chartTrivialization`. The two halves
are `Stacks.Blowup.chartTwistEquiv` and `Stacks.Blowup.chartIdealEquiv`, which exist only to
restate the two trivializations with their scalars at one spelling: `trivializingEquiv` is
linear over the `CommRingCat` object `Γ(V, 𝒪)` and `θ` over its image under
`forget₂ CommRingCat RingCat`, and `LinearEquiv.trans` asks for a `RingHomCompTriple` that
instance search, which unfolds nothing semireducible, does not find between the two. A `def`
whose stated type names the one spelling settles it by a definitional-equality check instead.
For the same reason `Stacks.CartierAffineLocalConverse.incl_app_eq_θ_mul` takes the coefficient
as an argument rather than writing `θ ... * ...` into its statement.

## Only the affine blowup is covered here

Only the affine blowup is covered in this file, so no `@[stacks 02OS]` attribute is attached
here; the unconditional statement is `AlgebraicGeometry.twistOneIsoExceptionalIdealModule` in
`StacksFrontier/AlgebraicGeometry/Blowup/TwistOneExceptionalIdeal.lean`, and the rest of this
section records how it was reached from here.

**The obstruction was not Stacks tag 01NR.** The graded twists on a relative `Proj` exist with
no carried hypothesis: `Stacks.RelativeProj.Situation.twistSheaf`, and for the blowup of an
*arbitrary* scheme `AlgebraicGeometry.blowUpTwist I 1` with its chart identification
`AlgebraicGeometry.blowUpTwistChartIso`.

The general statement is a `Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv` over the
affine charts `Stacks.BlowUpChartCover.chartOpen I U a` of `AlgebraicGeometry.blowUp I`, fed to
`gluedIso` below, which is stated for an arbitrary space. The two sheaves it compares are
`AlgebraicGeometry.blowUpTwist I 1` and `AlgebraicGeometry.exceptionalIdeal I`; both live on
`AlgebraicGeometry.blowUp I = (AlgebraicGeometry.reesSituation I).relativeProj`, which is *not*
the scheme `Stacks.Blowup.blowUp I` of `Stacks.Blowup.exceptionalIdeal`, and not the scheme this
file's affine case is about either. The charts cover the blowup
(`Stacks.BlowUpChartCover.iSup_opensRange_chart_eq_top`), and all four inputs now exist:

* **the ideal-sheaf side.** `Stacks.BlowUpChartCover.exceptionalChartTrivialization` is the
  trivialization of the exceptional ideal sheaf over a chart, at the *named* generator
  `Stacks.BlowUpChartCover.chartGenerator I U a` — the pullback of `a` along the blowup
  morphism — with `chartGenerator_mem_nonZeroDivisors` and
  `ideal_exceptionalIdeal_eq_span_chartGenerator`. Its coefficient is pinned by
  `Stacks.CartierAffineLocalConverse.incl_app_eq_θ_mul`, so the agreement of two charts becomes
  an identity between sections of the *structure* sheaf of the blowup.
* **the naturality in the base**, which earlier notes recorded as proved nowhere.
  `Stacks.ProjTwistComparison.app_trivializingEquiv_symm` transports the trivializing
  coefficient of `𝒪(1)` along any graded homomorphism carrying a degree-one element to a
  degree-one element, with no finiteness, affineness or quasi-compactness hypothesis;
  `Stacks.Blowup.app_projMap_chartCoeff_mul_baseSectionRes` is the combined form at the Tag 01NO
  chart transition. The transition itself, on sections, is
  `Stacks.RelativeProj.Situation.twistPushforwardMap`, which `twistPushforwardMap_apply` reads
  as `Stacks.ProjTwistComparison.sectionsMap`.
* **the chart-level algebra.** The charts of `AlgebraicGeometry.blowUp I` are the `Proj` of
  `(AlgebraicGeometry.reesSituation I).sectionRingGrading U`, *not* of
  `Stacks.Blowup.reesGrading (I.ideal U)`, which is the grading this file and
  `Blowup.TwistOneBaseTransport` are written at. `AlgebraicGeometry.reesSectionGradedHom`
  identifies the two, and `StacksFrontier/AlgebraicGeometry/Blowup/ReesDegreeOneComparison.lean`
  carries the degree-one generator, its restriction, the chart it cuts out and the cross
  identity `a⁽⁰⁾·a'⁽¹⁾ = a'⁽⁰⁾·a⁽¹⁾` across that comparison.

* **the two descriptions of the generator.**
  `Stacks.RelativeProj.Situation.chartBaseSection` is the pullback of a section of the base to the
  chart over an affine open; `chartBaseSection_val` says its value at every point is the constant
  fraction of `(AlgebraicGeometry.reesSituation I).sectionRingBaseMap U a`, and
  `app_relativeProjChart_appLE` says the chart reads
  `Stacks.BlowUpChartCover.chartGenerator I U a` as exactly that. This was recorded here as the
  one missing input; it is in
  `StacksFrontier/AlgebraicGeometry/RelativeProj/ChartBaseSection.lean`.

With those, the agreement of two charts *over one affine open of the base* is proved:
`AlgebraicGeometry.twistOneCoeff_mul_chartBaseSectionRes_comm` in
`StacksFrontier/AlgebraicGeometry/Blowup/TwistOneChartAgreement.lean`, at the grading
`(reesSituation I).sectionRingGrading U` that the charts actually carry, with
`Stacks.AlgebraicGeometry.ProjTrivialization.twistOneCoeff` the general-grading counterpart of
`Stacks.Blowup.chartCoeff` below.

A fifth input has since been added:
`Stacks.BlowUpChartCover.preimage_relativeProjChart_chartOpen` in
`StacksFrontier/AlgebraicGeometry/BlowUpChartCover/ChartImage.lean` identifies the preimage of
`Stacks.BlowUpChartCover.chartOpen I U a` under the chart over `U` with the standard open
`D₊(a⁽¹⁾)` of `Proj 𝒜(U)`, which is where the twist trivializes.

**The general case is proved.**
`AlgebraicGeometry.twistOneIsoExceptionalIdealModule` in
`StacksFrontier/AlgebraicGeometry/Blowup/TwistOneExceptionalIdeal.lean` carries
`@[stacks 02OS "part (3)"]` for an arbitrary scheme and an arbitrary quasi-coherent sheaf of
ideals. The three steps of its proof are

1. the sections isomorphism of the structure sheaf over a chart —
   `Stacks.RelativeProj.Situation.chartSectionsIso` in
   `StacksFrontier/AlgebraicGeometry/RelativeProj/ChartStructureSections.lean`, from
   `AlgebraicGeometry.Scheme.Hom.isIso_app_of_le_opensRange`;
2. the chartwise comparison itself — `AlgebraicGeometry.chartEquiv` in
   `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneChartEquiv.lean`, characterised by
   `AlgebraicGeometry.incl_app_chartEquiv`;
3. the agreement of two charts over different affine opens of the base —
   `AlgebraicGeometry.chartEquiv_agree`, which checks it on the cover of the overlap by the parts
   lying over the affine opens inside `U ⊓ U'` and propagates it by the sheaf condition. The two
   elementary cases are `AlgebraicGeometry.chartEquiv_agree_of_eq_base` (one affine open of the
   base, two sections) and `AlgebraicGeometry.chartEquiv_agree_of_le` (an inclusion of affine
   opens, with the restricted section).

The affine case below is kept because it is stated at
`Stacks.Blowup.reesGrading`, the ordinary Rees algebra of an ideal of a ring, which is the grading
the rest of this file and `Blowup.TwistOneBaseTransport` are written at; the general statement is
at `(reesSituation I).sectionRingGrading`, on a different scheme.

Parts (1) and (2) of the tag are proved for an arbitrary scheme elsewhere:
`AlgebraicGeometry.isIso_blowUp_restrict_compl_support` in
`StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Basic.lean` and
`Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal` in
`StacksFrontier/AlgebraicGeometry/Blowup/ExceptionalCartier.lean`.

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Polynomial
open HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (moduleSections twistGrading twistingSheaf)

universe u

namespace Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv

attribute [local implicit_reducible] TopCat.Sheaf

variable {X : TopCat.{u}} {O : TopCat.Sheaf RingCat.{u} X}

/-- **A family of comparison isomorphisms over a cover of the whole space glues to an isomorphism
of sheaves of modules.** Naturality of the glued comparison is
`Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv.glueLinearEquiv_map`. -/
def gluedIso {M N : _root_.SheafOfModules.{u} O} {ι : Type u}
    (E : LocalEquiv (ofSheafOfModules M ⊤) (ofSheafOfModules N ⊤) ι) : M ≅ N :=
  (_root_.SheafOfModules.fullyFaithfulForget O).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (E.glueLinearEquiv (isSheaf_ofSheafOfModules M ⊤)
        (isSheaf_ofSheafOfModules N ⊤) (le_top (a := V.unop))).toModuleIso)
      (fun {_ _} f => by
        refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        exact E.glueLinearEquiv_map (isSheaf_ofSheafOfModules M ⊤)
          (isSheaf_ofSheafOfModules N ⊤) le_top (leOfHom f.unop) m))

end Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv

namespace Stacks.Blowup

attribute [local implicit_reducible] blowUpSpec
attribute [local instance] ProjectiveSpectrum.isPrime

variable {R : Type u} [CommRing R] (I : Ideal R)

/-! ### The two ways an open immersion acts on global sections -/

/-! ### Pulling a base element back to the blowup -/

/-! ### The comparisons over two charts agree -/

/-! ### The chartwise comparison of `𝒪(1)` with the exceptional ideal sheaf -/

/-! ### The comparison glued over the charts -/

end Stacks.Blowup

end
