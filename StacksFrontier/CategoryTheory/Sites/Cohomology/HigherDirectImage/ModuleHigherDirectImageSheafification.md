# Higher direct images of module sheaves for a coarser topology

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.ModuleHigherDirectImageSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `J' ≤ J` be two topologies on a category `C` and `R` a sheaf of rings for `J`. The direct image `SheafOfModules.ofLE h R` to `J'` leaves the underlying presheaf of modules unchanged, so it is the forgetful functor `forgetOfLE` followed by `J'`-sheafification `sheafificationOfLE` (`forgetCompSheafificationOfLEIso`). Assume `HasSheafify` and `WEqualsLocallyBijective` for abelian groups on `J` and `J'`, and enough injectives in `SheafOfModules R`.

- `rightDerivedOfLEIso` (Tag 072W): the `p`-th right derived functor of the direct image is `(forgetOfLE h R).rightDerived p ⋙ sheafificationOfLE h R`, because sheafification is exact.
- `moduleCohomologyIso`: evaluated at `U`, that derived presheaf is `moduleCohomology R U p M`, because evaluation is exact.
- `isZero_rightDerived_ofLE_obj` (also assuming `J'.HasSheafCompose (forget AddCommGrpCat)`): if every object has a `J'`-covering family by members of a set `B` of objects and `moduleCohomology R U p M` is zero for `U` in `B`, the `p`-th higher direct image of `M` is zero, for any `p`. Each section of the cohomology presheaf dies on such a covering, so its sheafification is zero.
- `isZero_rightDerived_ofLE_obj_of_weakSerre`: the same for every `p > 0` and every `F` in a property `A` of sheaves of modules, when the vanishing holds for all such `p` and `F`; these are assumptions (2) and (3) of Tag 07A8, and `A` need not be a weak Serre subcategory.
- `isZero_homology_derivedPushforward_singleFunctor_obj`: under the hypotheses of `isZero_rightDerived_ofLE_obj`, and for any right derived functor `Rε` of the direct image on unbounded derived categories (with `SheafOfModules R` Grothendieck abelian), `Hᵖ(Rε(M[0]))` is zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [072W](https://stacks.math.columbia.edu/tag/072W) | `rightDerivedOfLEIso` | sheaves of modules, for a topology and a coarser one |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModuleHigherDirectImageSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
