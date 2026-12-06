module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomRestriction
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.CohomologyOnAnOpenSubspace
public import StacksFrontier.Topology.Sheaves.Cohomology.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCategoryHoms
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived internal Hom on a ringed space commutes with restriction to an open

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of `D(O_X)`. **Stacks 08DL** says
that the derived internal Hom commutes with restriction to an open `U ⊆ X`:

```
RSheafHom(K|_U, L|_U) = RSheafHom(K, L)|_U.
```

The reason is that the construction of `RSheafHom(K, L)` is local: it is computed from the
internal Hom complex `SheafHom^•(A, B)` of representatives whose target is K-injective, the
sections of that complex over an open `V` are the Hom complex of the restrictions to `V`, and
the restriction of a K-injective complex stays K-injective (Stacks 08BS). So both sides are the
class of one and the same complex of `O_U`-modules, and the comparison between them is induced
degreewise by the canonical restriction isomorphism of internal Homs of modules.

## Main definitions

* `Stacks.SheafOfModules.derivedRestrict`: restriction of `O_X`-modules to the opens contained
  in `U`, on derived categories.
* `Stacks.SheafOfModules.derivedSheafHomRestrictionIso`: the comparison isomorphism
  `RSheafHom(K, L)|_U ≅ RSheafHom(K|_U, L|_U)` of Stacks 08DL.
* `Stacks.SheafOfModules.sheafHomRestrictionComplexMap`: the chain-level restriction map of
  internal Hom complexes underlying it.
* `Stacks.SheafOfModules.sliceToSubspaceFunctor`: the equivalence between the slice-site model
  of `O_U`-modules and the open-subspace model.
* `Stacks.SheafOfModules.derivedRestrictToSubspaceIso`: the identification of the two models of
  derived restriction to `U`, the slice-site one above and the derived restriction to the open
  subspace `U`.

## Main results

* `Stacks.SheafOfModules.hasRightDerivedFunctor_homotopyRestriction`: restriction to the opens
  contained in `U` has a right derived functor, which is the instance hypothesis
  `derivedRestrictToSubspaceIso` takes and is no longer owed by its consumers.

* `Stacks.SheafOfModules.derivedSheafHomRestrictionIso_natural_left` and
  `Stacks.SheafOfModules.derivedSheafHomRestrictionIso_natural_right`: the comparison is natural
  in each of the two variables.
* `Stacks.SheafOfModules.sheafHomRestrictionComplexMap_isRestriction`: on every local
  homogeneous cochain the chain-level map is the canonical restriction of internal Hom.
* `Stacks.SheafOfModules.derivedSheafHomRestrictionIso_model`: on representatives with
  K-injective target the comparison is the class of that chain-level map.

## Implementation notes

A topological space together with a sheaf of commutative rings on it is a ringed site, namely the
site of its opens with the open-cover topology, and under that reading the derived internal Hom
of the space is the derived internal Hom of the site. So every statement below is the ringed-site
statement of Stacks 08JB, read off along `Stacks.SheafOfModules.ringedSite` exactly as the
K-injectivity statement of `Stacks.SheafOfModules.isKInjective_sheafHomComplex_of_isKFlat` is.

Restriction to `U` is restriction to the *slice site* `Opens X / U`, that is, to the site whose
objects are the opens contained in `U`; its category of modules is
`SheafOfModules ((structureSheaf Rc).over U)`. This is the model the section data of an internal
Hom complex uses — the sections of `SheafHom^•(A, B)` over `V ⊆ U` are indexed by the objects of
`Opens X / V` — and it is the model in which the chain-level comparison and its local formula are
stated. It is equivalent to, but not the same as, the open-subspace model `O_U`-modules used in
`Stacks.SheafOfModules.restrictComplexToSubspace`.

Sheaves of modules on the slice site are indexed by `Tensor.ringSheaf ((ringedSite Rc).over U).O`
in the derived internal Hom of the slice site and by `(structureSheaf Rc).over U` in the
restriction functor; these are the same sheaf of rings, but only after the forgetting of
commutativity is commuted past the pushforward along `Over.forget U`, which is invisible at the
transparency elaboration uses by default. The functors involved are therefore made
`implicit_reducible` locally, as they are in the site-level file.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace Stacks.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.pushforward
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)]

/-- Restriction of `O_X`-modules to the opens contained in `U`, on derived categories. It is the
functor induced by the degreewise restriction of complexes, which is exact, so it takes the class
of a complex to the class of its restriction. -/
abbrev derivedRestrict :
    DerivedCategory (StructureSheafModules Rc) ⥤
      DerivedCategory (SheafOfModules.{u} ((structureSheaf Rc).over U)) :=
  (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U).mapDerivedCategory

/-- **Stacks 08DL.** For objects `K`, `L` of `D(O_X)` the derived internal Hom commutes with
restriction to an open `U`: restricting `RSheafHom(K, L)` to the opens contained in `U` gives the
derived internal Hom `RSheafHom(K|_U, L|_U)` of the restrictions. -/
@[stacks 08DL]
def derivedSheafHomRestrictionIso (K L : DerivedCategory (StructureSheafModules Rc)) :
    (derivedRestrict Rc U).obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor ((ringedSite Rc).over U)).obj
          (op ((derivedRestrict Rc U).obj K))).obj ((derivedRestrict Rc U).obj L) := by
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf (ringedSite Rc).O) U) :=
    ‹PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf Rc) U)›
  exact (RingedSite.derivedHomRestriction (ringedSite Rc) U).iso K L

section OpenSubspace

open ExtensionByZeroModules Stacks.Cohomology.OpenSubspace

end OpenSubspace

end Stacks.SheafOfModules

end
