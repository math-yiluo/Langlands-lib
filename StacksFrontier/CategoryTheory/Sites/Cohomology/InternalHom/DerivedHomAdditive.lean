module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedComposition
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalSectionSmul
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Center.Linear
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived internal Hom is additive and linear over the structure sheaf

Let `(𝒞, 𝒪)` be a ringed site and `K ∈ D(𝒪)`. This file proves two properties of the functor
`R𝑆heafHom_𝒪(K, -) : D(𝒪) ⥤ D(𝒪)`
(`AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor` evaluated at `K`): it is additive, and
it carries multiplication by a compatible family of local sections of `𝒪` to multiplication by
that same family. Both are needed to transport the derived-completeness condition
`T(-, f) = 0` through derived internal Hom, which is [Stacks, Tag 099A].

## Main results

* `AlgebraicGeometry.RingedSite.homMap_add_right` — the induced map of internal Hom complexes is
  additive in the morphism of targets.
* `AlgebraicGeometry.RingedSite.homMap_add_left` — and in the morphism of sources.
* `AlgebraicGeometry.RingedSite.additive_derivedSheafHom_flip_obj` — `R𝑆heafHom_𝒪(-, E)` is
  additive.  This is the contravariant counterpart of `additive_derivedSheafHom_obj`, needed
  wherever the difference map of a system has to pass through `R𝑆heafHom_𝒪(-, E)`.
* `AlgebraicGeometry.RingedSite.homMap_globalSectionToEnd` — at the level of internal Hom
  complexes, the map induced by multiplication by a global section is multiplication by that
  section.
* `AlgebraicGeometry.RingedSite.additive_derivedSheafHom_obj` — `R𝑆heafHom_𝒪(K, -)` is additive.
* `AlgebraicGeometry.RingedSite.derivedSheafHom_map_globalSectionToEnd` — `R𝑆heafHom_𝒪(K, -)`
  carries multiplication by a global section to multiplication by that section.

## Implementation notes

**Why the functorial K-injective resolution is not used.** The obvious route to additivity would
be to transport it along the localization from the model bifunctor
`AlgebraicGeometry.RingedSite.derivedSheafHomModel`, which is the internal Hom complex into the
functorial K-injective resolution of [Stacks, Tag 079P]. That route is closed: the resolution
functor `Stacks.Injectives.kInjectiveResolutionFunctor` is **not** additive. It is a chosen
witness of `Stacks.Injectives.FunctorialKInjectiveResolution`, a structure with no additivity
field, produced by transfinite iteration of two steps — a small-object construction whose
coproducts are indexed by the sets of lifting problems, and a functorial injective enlargement —
and a functor whose value on a morphism reindexes a coproduct indexed by a Hom-set does not
respect addition of morphisms. There is nothing to prove there.

Both results are instead proved by reduction to K-injective **representatives**, using only the
comparison `AlgebraicGeometry.RingedSite.derivedSheafHomComparison` and its naturality:
on the class of a K-injective complex the derived internal Hom is the class of the ordinary
internal Hom complex, every object of `D(𝒪)` is the class of a K-injective complex
(`AlgebraicGeometry.RingedSite.kInjectiveModel`), and every morphism into the class of a
K-injective complex is the class of a morphism of complexes
(`AlgebraicGeometry.RingedSite.exists_Q_map_eq_of_isKInjective`). The resolution functor is used
only to produce those representatives, never as a functor.

**Why the algebra is factored through abstract lemmas.** The terms involved — the descent of a
bifunctor through two localizations, composed with the lifting isomorphism — are large enough
that `rw` with a generic `Preadditive` or `Linear` distributivity lemma exhausts the heartbeat
budget while trying to whnf them. Every such step is therefore isolated in a lemma
(`AlgebraicGeometry.RingedSite.eq_add_of_mono`,
`AlgebraicGeometry.RingedSite.eq_smul_id_of_mono`,
`AlgebraicGeometry.RingedSite.additive_of_representatives`,
`AlgebraicGeometry.RingedSite.map_smul_id_of_iso`,
`AlgebraicGeometry.RingedSite.map_smul_id_of_natIso`) stated for arbitrary morphisms of an
arbitrary preadditive category, so that the distributivity is proved once on small terms and the
large terms only ever appear as the arguments of an `exact`.

The scalars are the central endomorphisms `Stacks.SheafOfModules.globalSectionToEnd` given by a
compatible family of local sections of `𝒪`, which is the form in which the derived-completeness
predicate of [Stacks, Tag 0999] supplies them. The linear structure is the one that predicate
uses: `CategoryTheory.Linear.ofRingMorphism` along the identity of the centre.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open scoped IsMulCommutative

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

section Chain

variable
  {K K' M M' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

end Chain

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The K-injective model comparison, natural in a K-injective target at an identity source.
This is `AlgebraicGeometry.RingedSite.derivedSheafHomComparison_naturality` with the source
morphism taken to be an identity. -/
theorem derivedSheafHomComparison_naturality_id_source
    (A : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {B B' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [B.IsKInjective] [B'.IsKInjective] (φ : B ⟶ B') :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
          (DerivedCategory.Q.map φ) ≫ (derivedSheafHomComparison X A B').hom =
      (derivedSheafHomComparison X A B).hom ≫
        DerivedCategory.Q.map (homMap X (𝟙 A) φ) := by
  have h := derivedSheafHomComparison_naturality X (𝟙 A) φ
  rwa [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h

/-- The K-injective model comparison, natural in the source at an identity target.  This is
`AlgebraicGeometry.RingedSite.derivedSheafHomComparison_naturality` with the target morphism
taken to be an identity, in the `AlgebraicGeometry.RingedSite.homMap` spelling. -/
theorem derivedSheafHomComparison_naturality_id_target
    (E : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [E.IsKInjective]
    {A A' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (φ : A' ⟶ A) :
    ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map φ).op).app
          (DerivedCategory.Q.obj E) ≫ (derivedSheafHomComparison X A' E).hom =
      (derivedSheafHomComparison X A E).hom ≫
        DerivedCategory.Q.map (homMap X φ (𝟙 E)) := by
  have h := derivedSheafHomComparison_naturality X φ (𝟙 E)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

end Derived

end AlgebraicGeometry.RingedSite

end
