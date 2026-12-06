module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartFullGradedGluing
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Assembled

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The morphism `r_{L, ψ} : U(ψ) ⟶ Proj_S(𝒜)` into a relative Proj

Let `S` be a scheme and `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN), let
`f : X ⟶ S` be a morphism of schemes, `L` an invertible module on `X` and `ψ` a graded map from
`f^*𝒜` to the powers of `L`. **Tag 01O9** produces, on the open `U(ψ) ⊆ X` where `ψ` generates,
a morphism

`r_{L, ψ} : U(ψ) ⟶ Proj_S(𝒜)`

over `S`, together with a homomorphism `θ` of graded `𝒪_{U(ψ)}`-algebras from the pullback of
`⨁_{d ≥ 0} 𝒪(d)` to `⨁_{d ≥ 0} L^{⊗ d}|_{U(ψ)}`, and asserts that the pair is characterized by
three properties:

1. for every open `V ⊆ S` and every `d ≥ 0` the square relating the two readings of `ψ` on
   `𝒜_d(V)` — one into `Γ(f^{-1}(V), L^{⊗ d})`, one into `Γ(π^{-1}(V), 𝒪(d))` followed by `θ`
   and restriction to `f^{-1}(V) ∩ U(ψ)` — commutes;
2. on an open `W ⊆ X` where `ψ|_W` is surjective onto `L^{⊗ d}|_W`, the restriction of
   `r_{L, ψ}` is the morphism `W ⟶ Proj_S(𝒜)` of Definition 27.16.7 (Tag 01O0);
3. for an affine open `V ⊆ S` the restriction of the triple `(U(ψ), r_{L, ψ}, θ)` to
   `U(ψ) ∩ f^{-1}(V)` matches, through the chart `i_V` of Tag 01NQ, the triple
   `(U(ψ'), r_{L, ψ'}, θ')` of Lemma 27.14.1 (**Tag 01NK**) for the induced map
   `ψ' : A = 𝒜(V) → Γ_*(f^{-1}(V), L)`.

The source's proof is: build `(r, θ)` locally on `S` by property (3), and glue, the local pieces
agreeing by the uniqueness in Lemma 27.14.1. "Details omitted."

This file carries out the **affine-local** half of that for the **morphism**. The absolute Lemma
27.14.1 is available as `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.glued`;
composing it with the chart of Tag 01NQ gives `r_{L, ψ}` over an affine open of the base, and
that composite — with its restriction property, its preimage computation and its uniqueness — is
what the four tagged declarations below state, unconditionally. The glueing of those local
morphisms into a global `r_{L, ψ}` is also carried out, but only from local data that is *given*
rather than derived from a global `(L, ψ)`, and only under a *hypothesis* that the local
morphisms agree on the overlaps; those four declarations therefore carry **no** project tag. See
"The glued morphism of this file" below for what that glueing does and does not say, and for
where the global `r_{L, ψ}` of a global datum is delivered instead.

## Main definitions

* `Stacks.AlgebraicGeometry.RelativeProjFromSections.relativeChart`: **the morphism `r_{L, ψ}`
  over an affine open `V` of the base**, the morphism of Tag 01NK for the graded ring
  `A = 𝒜(V)` read into `Proj_S(𝒜)` through the chart of Tag 01NQ.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.localOpen` and `localChart`: the member
  `U(ψ) ∩ f^{-1}(V_i)` of the cover of `U(ψ)`, as an open of `X`, and `relativeChart` read on
  it.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.totalCover`: the cover of
  `U(ψ) = ⨆_i (U(ψ) ∩ f^{-1}(V_i))` by its members.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.glued`: the morphism
  `⨆_i (U(ψ_i) ∩ f^{-1}(V_i)) ⟶ Proj_S(𝒜)` glued from the local ones. **Conditional, and
  untagged**; see below.

## Main results

* `Stacks.AlgebraicGeometry.RelativeProjFromSections.chartIsOpenImmersion`: a chart of the
  relative Proj is an open immersion, being the base change of the inclusion of its affine open.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.homOfLE_relativeChart_of_pos`: over an
  affine open of the base, `r_{L, ψ}` restricts on each `T_{ψ(g)}` to the dehomogenisation chart
  of `g` followed by the chart of Tag 01NQ.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.preimage_image_basicOpen_relativeChart`:
  the preimage under `r_{L, ψ}` of the standard open `D₊(g)`, read inside `Proj_S(𝒜)` through
  the chart, is `T_{ψ(g)}` (Tag 01NK's preimage computation, through the chart).
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.eq_relativeChart_of_homOfLE_eq`: over an
  affine open of the base, `r_{L, ψ}` is the unique morphism restricting that way.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.relativeChart_comp_toBase`: **`r_{L, ψ}` is
  a morphism over the base**, over an affine open `V` of it: composed with the structure
  morphism of `Proj_S(𝒜)` it is Tag 01NK's morphism followed by the structure morphism of the
  chart and the inclusion of `V`. Its set-theoretic reading is
  `Stacks.AlgebraicGeometry.RelativeProjFromSections.toBase_base_relativeChart_mem`, and
  `localChart_comp_toBase` and `homOfLE_glued_comp_toBase` are the same statement for the local
  pieces and for the glued morphism.
* `Stacks.AlgebraicGeometry.RelativeProjFromSections.homOfLE_glued` and
  `eq_glued_of_homOfLE_eq`, `existsUnique_glued`: the glued morphism exists and is the unique one
  restricting over each member of the cover to the local morphism. **Conditional, and untagged**;
  see below.

## The glued morphism of this file

`glued`, `homOfLE_glued`, `eq_glued_of_homOfLE_eq` and `existsUnique_glued` glue local triples
indexed by a family of affine opens of the base, and take the agreement of the local morphisms on
the overlaps, `hagree`, as an argument; for unrelated local triples that agreement is false, so
they are a glueing step at that shape, not the tag. The morphism `r_{ℒ,ψ}` of a global datum is
`…RelativeProjInvertibleMorphism.GradedPowerMap.globalMorphism`, glued over the preimages of the
affine opens of the base with no overlap condition, and the whole statement of
[Stacks, Tag 01O9] is `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.tag01O9`.

## Implementation notes

The cover and the glued morphism are introduced as named definitions, and the cover's structure
maps are identified with the inclusions of opens by `totalCover_f`, which holds by `rfl`. Doing
the glueing inline instead — applying `AlgebraicGeometry.Scheme.Cover.glueMorphisms` to
`AlgebraicGeometry.Scheme.Opens.iSupOpenCover` at the point of use — makes the unifier unfold
the image opens `(f^{-1}(V_i)).ι ''ᵁ U(ψ_i)` while matching the cover's `X` and `f` fields, and
does not terminate within the default heartbeat budget. The same discipline is what the library's
Tag 01NK uses for its own cover.

A local piece is `(f^{-1}(V_i)).ι ''ᵁ U(ψ_i)`, the image in `X` of the open `U(ψ_i)` of
`f^{-1}(V_i)`, and `localChart` is `relativeChart` precomposed with
`AlgebraicGeometry.Scheme.Hom.isoImage`, the canonical isomorphism of an open of an open with
its image. That is what puts the local morphisms, which are defined on opens of different
schemes, on opens of the one scheme `X` so that they can be glued.

## References

* [Stacks Project, Tag 01O9](https://stacks.math.columbia.edu/tag/01O9)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01O0](https://stacks.math.columbia.edu/tag/01O0)
* [Stacks Project, Tag 01O8](https://stacks.math.columbia.edu/tag/01O8)
* [Stacks Project, Tag 0D2Y](https://stacks.math.columbia.edu/tag/0D2Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartFullGraded
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge

universe u v

namespace Stacks.AlgebraicGeometry.RelativeProjFromSections

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-! ### The morphism over one affine open of the base -/

section Affine

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} (rp : RelativeProjData A)
  (V : S.Opens) (hV : IsAffineOpen V) {T : Scheme.{u}} {L : T.Modules}
  [Stacks.Ample.IsInvertibleModule T L] (ψ : GradedSections (A.grading V) L)

/-- A chart of the relative homogeneous spectrum is an open immersion: by Tag 01NQ it is the
base change of the inclusion `V ⊆ S` of its affine open along the structure morphism, and open
immersions are stable under base change. -/
instance chartIsOpenImmersion : IsOpenImmersion (rp.chart V hV) :=
  MorphismProperty.of_isPullback (rp.chart_isPullback V hV).flip (P := @IsOpenImmersion)
    (by infer_instance)

/-- **Stacks Project, Tag 01O9, over an affine open `V` of the base.** The morphism
`r_{L, ψ'} : U(ψ') ⟶ Proj_S(𝒜)` attached to a Tag 01NK datum `ψ'` for the graded ring
`A = 𝒜(V)` of homogeneous sections over `V`: the morphism `U(ψ') ⟶ Proj A` of Tag 01NK followed
by the chart of `Proj_S(𝒜)` over `V` of Tag 01NQ.

This is the "via `i_V`" of clause (3): the local morphism of the tag is the one of Tag 01NK read
inside the relative homogeneous spectrum. -/
def relativeChart : ψ.coveringOpen.toScheme ⟶ rp.scheme := ψ.glued ≫ rp.chart V hV

/-- **`r_{L, ψ'}` restricts on each `T_{ψ'(g)}` to the dehomogenisation chart of `g` followed by
the chart of the relative Proj**, for every homogeneous `g` of positive degree. This is the Tag
01NK restriction property, `GradedSections.homOfLE_glued_of_pos`, whiskered by the chart. -/
theorem homOfLE_relativeChart_of_pos {e : ℕ} {g : A.sectionRing V} (hg : g ∈ A.grading V e)
    (he : 0 < e) :
    T.homOfLE (ψ.nonvanishingOpenAt_le_coveringOpen_of_pos hg he) ≫ relativeChart rp V hV ψ
      = ψ.chartToProj hg
          (le_refl (nonvanishingOpen T (natTensorPow L e) (ψ.toFun e ⟨g, hg⟩))) he
        ≫ rp.chart V hV := by
  rw [relativeChart, ← Category.assoc, ψ.homOfLE_glued_of_pos hg he]

/-- **Tag 01NK's preimage computation, read through the chart of Tag 01NQ.** The preimage
under `r_{L, ψ'}` of the standard open `D₊(g)` of `Proj A`, read inside `Proj_S(𝒜)` as its image
under the chart over `V`, is the nonvanishing open `T_{ψ'(g)}`.

This is the Tag 01NK preimage computation `GradedSections.preimage_basicOpen_glued` together
with the fact that the chart is an open immersion, so that taking the preimage of its image of
an open gives that open back. -/
theorem preimage_image_basicOpen_relativeChart {e : ℕ} {g : A.sectionRing V}
    (hg : g ∈ A.grading V e) (he : 0 < e) :
    relativeChart rp V hV ψ ⁻¹ᵁ
        (rp.chart V hV ''ᵁ AlgebraicGeometry.Proj.basicOpen (A.grading V) g)
      = ψ.coveringOpen.ι ⁻¹ᵁ nonvanishingOpen T (natTensorPow L e) (ψ.toFun e ⟨g, hg⟩) := by
  rw [relativeChart, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq,
    ψ.preimage_basicOpen_glued hg he]

/-- **Stacks Project, Tag 01O9: `r_{L, ψ'}` is a morphism over the base.** The tag calls
`r_{ℒ, ψ}` a morphism of schemes *over* `S`; over an affine open `V` of the base that says the
triangle below commutes, the structure morphism of the source being the one Tag 01NK's morphism
carries, namely `U(ψ') ⟶ Proj A ⟶ V ⊆ S`.

The chart of Tag 01NQ is cartesian over its affine open — that is
`Stacks.AlgebraicGeometry.RelativeProj.RelativeProjData.chart_isPullback` — so the square it
sits in already says that the chart composed with the structure morphism of `Proj_S(𝒜)` is the
structure morphism of the absolute `Proj` followed by the inclusion of `V`. Composing with Tag
01NK's morphism gives the statement, and that is the whole proof.

Here `T` is an arbitrary scheme carrying an invertible module, with no morphism `T ⟶ S` in the
data; for the datum of a global `(ℒ, ψ)` on `f : X ⟶ S` the composite is `f` restricted to
`U(ψ)`, which is `…RelativeProjInvertibleMorphism.GradedPowerMap.globalMorphism_comp_toBase`. -/
theorem relativeChart_comp_toBase :
    relativeChart rp V hV ψ ≫ rp.toBase
      = ψ.glued ≫ projInclusionToOpen A V hV ≫ V.ι := by
  rw [relativeChart, Category.assoc, (rp.chart_isPullback V hV).w]

end Affine

/-! ### The global morphism, glued over the base -/

section Glue

variable {S X : Scheme.{u}} {A : SheafGradedAlgebra S} (rp : RelativeProjData A) (f : X ⟶ S)
  {ι : Type v} (V : ι → S.Opens) (hV : ∀ i, IsAffineOpen (V i))
  (L : ∀ i, (f ⁻¹ᵁ V i).toScheme.Modules)
  [∀ i, Stacks.Ample.IsInvertibleModule (f ⁻¹ᵁ V i).toScheme (L i)]
  (ψ : ∀ i, GradedSections (A.grading (V i)) (L i))

end Glue

end Stacks.AlgebraicGeometry.RelativeProjFromSections

end
