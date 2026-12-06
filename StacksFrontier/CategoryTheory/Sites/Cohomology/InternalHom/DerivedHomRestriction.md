# Derived internal Hom commutes with restriction to a slice site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site `X = (C, O)` (universes `RingedSite.{u, u, u}`) and an object `U` of `C`, the file proves that restriction of derived internal Hom to the slice site over `U` is naturally isomorphic to the derived internal Hom of the two restrictions (Tag 08JB).

- `sheafHomRestrictionComplexIso X U A B`: for complexes `A`, `B`, an isomorphism between the restriction of `SheafHom(A, B)` and `SheafHom(A|_U, B|_U)`, built sectionwise by restricting homogeneous cochains; `sheafHomRestrictionComplexIso_isRestriction` says that each local homogeneous component is the canonical restriction isomorphism (the property `IsInternalHomRestrictionMap`), and `sheafHomRestrictionComplexIso_natural` gives naturality in both complexes.
- `restriction_isKInjective`: the restriction of a K-injective complex is K-injective.
- `DerivedHomRestriction X U`: a structure holding a chain map `complexMap` with the restriction property, isomorphisms `iso K L : RHom(K, L)|_U ≅ RHom(K|_U, L|_U)` for all `K`, `L` in `D(O)`, their naturality in each variable (`natural_left`, `natural_right`), and `model`: for a K-injective `B`, `iso` at the classes of `A`, `B` is the class of `complexMap A B` through `restrictionSourceComparison` and `restrictionTargetComparison`. `DerivedHomRestriction.complexMap_apply` gives the action of `complexMap` on a local homogeneous cochain.
- `derivedHom_restriction_exists`: assuming `HasSheafify` for `X` and for the slice site and that restriction of modules to `U` preserves finite limits and finite colimits, such a structure exists; `derivedHomRestriction` is a chosen one.

On K-injective targets both sides are classes of internal Hom complexes, compared by `sheafHomRestrictionComplexIso`. `extendIsoFromResolution` is a general lemma: for a localization functor `Q` and an endofunctor `R` with an augmentation `𝟭 ⟶ R` inverted by `Q`, a family of isomorphisms given on objects satisfying a property that holds on the image of `R`, and natural between them, extends to an isomorphism of functors on the localization with the same components there. Applied with the functorial K-injective resolution to the source and target functors of the comparison, it gives `iso`.

The module docstring lists the restriction property and the model identification of `derivedHomRestriction` as separate results; in the file they are the fields of the structure.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08JB](https://stacks.math.columbia.edu/tag/08JB) | `DerivedHomRestriction.complexMap_apply` | restriction on local homogeneous cochains |
| [08JB](https://stacks.math.columbia.edu/tag/08JB) | `derivedHom_restriction_exists` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 51 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.derivedHomRestriction_complexMap_isRestriction`, `AlgebraicGeometry.RingedSite.derivedHomRestriction_model`, `AlgebraicGeometry.RingedSite.restrictionPreservesZero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
