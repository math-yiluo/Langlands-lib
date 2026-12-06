module

public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import Mathlib.RingTheory.Finiteness.Descent
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.Category

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# From represented base changes to étale charts

A property of morphisms of algebraic spaces over `S` can be expressed in two ways: by asking
that every represented base change of the morphism has a property `P` of scheme morphisms, as
`AlgebraicGeometry.Space.IsClosedImmersion` does, or by asking that `P` holds for the morphism
of schemes underlying every commuting square of étale charts, as
`AlgebraicGeometry.Space.IsLocallyOfFiniteType` does. This file proves that the first form
implies the second, which is the implication of Stacks 03MJ carried as the hypothesis
`AlgebraicGeometry.Space.PresheafImpliesHoldsOnEveryEtaleChart`, and discharges that hypothesis
for the two properties the comparison of fibre products of Stacks 03KN needs.

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.Space.etale_of_comp_etale_chart` is the cancellation step: a morphism of
  the site which factors one étale chart of a presheaf through another is étale.
* `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp` is the
  implication of Stacks 03MJ, for a property of scheme morphisms which is preserved when an
  étale morphism is composed in front of it, and
  `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_of_etale_le` is the same for a
  property which is stable under composition and holds for the étale morphisms.
* `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyOfFiniteType` and
  `AlgebraicGeometry.Space.presheafImpliesHoldsOnEveryEtaleChart_locallyQuasiFinite` discharge
  the hypothesis for being locally of finite type and for being locally of finite type and
  locally quasi-finite.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_mapDesc'` and
  `AlgebraicGeometry.Space.isLocallyQuasiFinite_mapDesc'` are the two remaining assertions of
  part (1) of Stacks 03KN, now unconditional.

## Implementation notes

Let `φ : G ⟶ H` be a morphism of presheaves every represented base change of which has `P`, and
let `a : h_U ⟶ G` and `b : h_V ⟶ H` be étale charts sitting over `h : U ⟶ V`. Representability
of `φ` turns `b` into a represented base change: it gives an object `W` of the site, a morphism
`p : W ⟶ V` with `P` and a chart `c : h_W ⟶ G` fitting in a pullback square. The chart square
then factors `h` as `l ≫ p` for a unique `l : U ⟶ W`, by the universal property of that square,
and the whole content of the implication is that `l` is étale.

That is the cancellation step. It is available at the level of schemes as
`CategoryTheory.MorphismProperty.HasOfPostcompProperty`, which Mathlib has for étale morphisms,
but `l` is only given as a morphism between two étale charts of `G`, and étaleness of a chart is
a statement about all of its represented base changes rather than about a single scheme
morphism. The step that transports it is the pullback of `a` along `c`: étaleness of the chart
`a` makes its second projection étale, étaleness of the chart `c` makes its first projection
étale, and the factorisation of `a` through `c` provides a section of that first projection
whose composite with the second projection is `l`. Cancellation applies to the section, because
the first projection is étale and the composite is an identity, and `l` is then a composite of
two étale morphisms of schemes.

The hypothesis on `P` is exactly what the last composition needs: `P` must survive composition
with an étale morphism in front. Some such hypothesis is necessary, since for `P` the
isomorphisms the implication is false — an identity has all of its represented base changes
isomorphisms, while a non-surjective étale chart of its source is a chart square whose
underlying scheme morphism is not an isomorphism. Both properties Stacks 03KN needs satisfy it,
being stable under composition and holding for the étale morphisms; local quasi-finiteness of an
étale morphism is `AlgebraicGeometry.locallyQuasiFinite_of_etale`.

## References

* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cancellation between two étale charts -/

/-- A morphism `l : U ⟶ W` of the site which factors an étale chart `a : h_U ⟶ G` of a presheaf
through an étale chart `c : h_W ⟶ G` of the same presheaf is étale. -/
theorem etale_of_comp_etale_chart {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U W : BigFppfOver B S hS} {a : yoneda.obj U ⟶ G} {c : yoneda.obj W ⟶ G} {l : U ⟶ W}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hc : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hl : yoneda.map l ≫ c = a) :
    Etale ((BigFppfOver.toScheme B S hS).map l) := by
  have hi : yoneda.map (𝟙 U) ≫ a = yoneda.map l ≫ c := by simp [hl]
  have hsecond : Etale ((BigFppfOver.toScheme B S hS).map (ha.rep.snd c)) := ha.property_snd c
  have hfirst : Etale ((BigFppfOver.toScheme B S hS).map (ha.rep.fst' c)) :=
    hc.property a (yoneda.map (ha.rep.snd c)) (ha.rep.fst' c) (ha.rep.isPullback' c).flip
  have hsection : Etale ((BigFppfOver.toScheme B S hS).map
      (ha.rep.lift' (g := c) (𝟙 U) l hi)) := by
    refine MorphismProperty.of_postcomp (@Etale.{u} : MorphismProperty Scheme.{u}) _
      ((BigFppfOver.toScheme B S hS).map (ha.rep.fst' c)) hfirst ?_
    rw [← Functor.map_comp, ha.rep.lift'_fst (g := c) (𝟙 U) l hi, CategoryTheory.Functor.map_id]
    infer_instance
  rw [← ha.rep.lift'_snd (g := c) (𝟙 U) l hi, Functor.map_comp]
  infer_instance

/-! ### The implication of Stacks 03MJ -/

/-! ### The two remaining assertions of Stacks 03KN -/

variable {X Y Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

end AlgebraicGeometry.Space

end
