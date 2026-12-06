# Compatible enlargements killing kernels and covering images

Module `StacksFrontier.Homology.DerivedCategory.SubcomplexEnlargement.CompatibleEnlargements`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `f : A →+* B` of commutative rings, `exists_enlargements_killing_kernel_and_covering_image` gives a cardinal `κ`, depending only on `f`, with the following property. Let `T` be any left derived functor of degreewise extension of scalars followed by `Q`, with unit `α`, and `b` a map from the degreewise extension of scalars of a complex `M` to a complex `N` such that `α.app M ≫ Q.map b` is an isomorphism in `D(B)`. Then any pair of subcomplexes of `M` and `N` compatible with `b` has a compatible enlargement. In every degree, the kernel of their cohomology comparison dies upon enlarging, and each old target class maps to a class in the image of the enlarged comparison. The disjoint union of the enlarged terms has size at most the maximum of `κ` and the size of the original pair.

The proof uses the filtered system of bounded compatible pairs covering the ambient complexes, and commutation of the two cohomology constructions with filtered colimits. The cardinal bounds allow all of the needed classes in all degrees to be treated at one stage. It does not assert that this single stage has an invertible comparison.

`forall_of_kernel_comp_eq_zero` and `forall_exists_of_imageSubobject_le` read the conditions `kernel.ι f ≫ g = 0` and `imageSubobject f ≤ imageSubobject g` elementwise for modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYI](https://stacks.math.columbia.edu/tag/0GYI) | `exists_enlargements_killing_kernel_and_covering_image` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/CompatibleEnlargements.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
