# Derived sections with support in a subset of the spectrum

Module `StacksFrontier.RingTheory.LocalCohomology.SectionsWithSupport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a subset T of Spec A and an A-module M, `sectionsWithSupportIn A T M` is the supremum of the I-power-torsion submodules `I.primaryComponent M` over the ideals I with V(I) ⊆ T. A linear map carries these submodules into each other, so restriction gives an additive functor `sectionsWithSupportInFunctor` on `ModuleCat A`, whose action on elements is the original map (`sectionsWithSupportInFunctor_map_val`).

`hasPointwiseRightDerivedSectionsWithSupportIn` shows that this functor, applied on the homotopy category of unbounded complexes and followed by the localization, has a pointwise right derived functor; the proof uses enough injectives and K-injective resolutions of every complex. `derivedSectionsWithSupportIn` is the resulting total right derived functor on the unbounded derived category, `derivedSectionsWithSupportInUnit` its comparison map, and `derivedSectionsWithSupportIn_isRightDerivedFunctor` records that the pair is a right derived functor. `localCohomologyWithSupportIn A T K i` is the degree-i cohomology of the derived functor applied to K.

The module docstring also announces a version on the bounded-below derived category, which the file does not hold.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0EF4](https://stacks.math.columbia.edu/tag/0EF4) | `sectionsWithSupportInFunctor` | local_cohomology_with_support_in_t |
| [0EF4](https://stacks.math.columbia.edu/tag/0EF4) | `derivedSectionsWithSupportIn` | local_cohomology_with_support_in_t |
| [0EF4](https://stacks.math.columbia.edu/tag/0EF4) | `localCohomologyWithSupportIn` | local_cohomology_with_support_in_t |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/SectionsWithSupport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 9 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.derivedSectionsWithSupportInPlus`, `Stacks.LocalCohomology.localCohomologyWithSupportInPlus`, `Stacks.LocalCohomology.torsionOf_submodule_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
