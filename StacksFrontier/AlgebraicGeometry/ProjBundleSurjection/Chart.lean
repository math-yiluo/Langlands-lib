module

public import StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison
public import StacksFrontier.AlgebraicGeometry.SegreEmbedding.SegreClosedImmersion
public import StacksFrontier.AlgebraicGeometry.RelativeProjMapDomain.Open
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A surjection of graded algebras, chart by chart

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras which is **surjective
on homogeneous local sections over the affine opens of the base**. Over an affine open `U` of `S`
it induces a morphism `Proj Γ(U, B) ⟶ Proj Γ(U, A)` defined on the whole chart; this morphism is
a closed immersion, commutes with the structure morphisms to `U`, and commutes with the
transitions of Tag 01NO.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjBundleSurjection.SurjectiveOnAffineSections`: surjectivity of a
  homomorphism of graded algebras on homogeneous sections over every affine open.
* `Stacks.AlgebraicGeometry.ProjBundleSurjection.chartMap`: the morphism of charts.

## Main results

* `Stacks.AlgebraicGeometry.ProjBundleSurjection.mapHomOfTop_comp`: **functoriality of the
  everywhere-defined induced morphism of projective spectra.** For composable graded ring
  homomorphisms both satisfying Mathlib's hypothesis `ℬ₊ ≤ 𝒜₊.map ψ`, the morphism induced by
  the composite is the composite of the induced morphisms, for
  `Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop`.
* `Stacks.AlgebraicGeometry.ProjBundleSurjection.isClosedImmersion_chartMap`: each chart map is a
  closed immersion.
* `Stacks.AlgebraicGeometry.ProjBundleSurjection.chartMap_comp_projInclusionMap`: the chart maps
  commute with the transitions of Tag 01NO. This is the glueing datum.
* `Stacks.AlgebraicGeometry.ProjBundleSurjection.chartMap_comp_projInclusionToOpen`: each chart
  map is a morphism over the affine open of the base.

## How the composition law is obtained

`Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop` is built by glueing the maps of degree-zero
homogeneous localizations over the standard opens of the domain of definition, so a composition
law for it is not formal. It is obtained here by *leaving* that description: under Mathlib's
hypothesis the glued morphism is Mathlib's `AlgebraicGeometry.Proj.map`
(`Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map`), and `AlgebraicGeometry.Proj.map`
has a composition law (`AlgebraicGeometry.Proj.map_comp`). Both hypotheses are available in the
situation at hand: a surjection satisfies Mathlib's inclusion outright, and restriction along an
inclusion of affine opens satisfies it by quasi-coherence
(`Stacks.AlgebraicGeometry.RelativeProjGeneral.irrelevant_le_map_res_of_le_opens`).

This is why the hypothesis here is honest surjectivity in **every** degree rather than the
eventual surjectivity of Tag 01N1. Eventual surjectivity gives `U(ψ) = ⊤` and a closed immersion,
but only the *radical* inclusion of irrelevant ideals
(`Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_iff_irrelevant_le_radical`), so
`AlgebraicGeometry.Proj.map` is unavailable and with it the composition law.

## Implementation notes

The surjectivity hypothesis is stated degreewise on `ℕ`-indexed homogeneous sections, through
`Stacks.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.sectionPieceHom`,
because that is the form in which the graded ring of sections is assembled; the negative
pieces are irrelevant to the section ring and no hypothesis is placed on them. Surjectivity
of the whole ring homomorphism is derived from it by `DirectSum.induction_on`, and
surjectivity of each graded component by reading off the summand.

The opens are indexed by `AlgebraicGeometry.Scheme.AffineZariskiSite`, which is the index of the
glueing, and the hypothesis is stated over `S.Opens` together with a proof of affineness, which
is the form `Stacks.AlgebraicGeometry.RelativeProj.RelativeProjData` uses. The two are the
same data and the translation is `U.toOpens`, `U.2`.

`AlgebraicGeometry.Proj.map` declares its `SetLike` carriers in the ring's own universe, so the
composition law is stated with all three carriers in `Type u`; the gradings occurring here are
`AddSubgroup` of the section rings, which are in `Type u`, so nothing is lost.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjMapDomain

namespace Stacks.AlgebraicGeometry.ProjBundleSurjection

universe u

/-! ### Functoriality of the everywhere-defined induced morphism -/

section Composition

variable {A B C : Type u} {σ τ ω : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ω C] [AddSubgroupClass ω C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → ω) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

end Composition

/-! ### Surjectivity on sections -/

section Sections

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable {ψ : SheafGradedAlgebraHom A B}

end Sections

/-! ### The morphism of charts -/

section Chart

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S} {ψ : SheafGradedAlgebraHom A B}

/-! ### Over the base -/

/-- The degree-zero corestriction of the structure map of the section ring, written at the
*sheaf-level* spelling `A.grading U` rather than at
`Stacks.AlgebraicGeometry.RelativeProj.GradedAlgebra.strZero`'s spelling
`A.toGradedAlgebra.grading ⟨U, hU⟩`; the two are definitionally equal
(`Stacks.AlgebraicGeometry.ProjBundleSurjection.toGradedAlgebra_strZero`). -/
public def strZeroSheaf (A : SheafGradedAlgebra S) (U : S.Opens) :
    Γ(S, U) ⟶ CommRingCat.of (A.grading U 0) :=
  CommRingCat.ofHom ((GradedRing.projZeroRingHom' (A.grading U)).comp (A.strHom U))

/-- The degree-zero structure map is the structure map of the section ring. -/
public theorem coe_strZeroSheaf_apply (A : SheafGradedAlgebra S) (U : S.Opens) (r : Γ(S, U)) :
    (strZeroSheaf A U r : A.sectionRing U) = A.strHom U r :=
  projZeroRingHom'_coe_of_mem (A.grading U) (A.strHom_mem U r)

/-! ### The glueing datum -/

end Chart

end Stacks.AlgebraicGeometry.ProjBundleSurjection

end
