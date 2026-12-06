# Perfect objects are the compact objects of the derived category

Module `StacksFrontier.Homology.Perfect.Characterizing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a ring, not necessarily commutative, with `R` and its modules in the same universe `u`, and let `D(R)` be the derived category of `R`-modules. Perfectness is `IsPerfect`; compactness, `StacksIsCompactObject.{u}`, is tested against coproducts indexed by types in `Type u`.

- `isPerfect_eq_triangEnvelope_singleton_regularModule` (Stacks 0ATI): the perfect objects are exactly the triangulated envelope of `R[0]`, the smallest strictly full, saturated, triangulated subcategory of `D(R)` containing `R` in degree zero.
- `isPerfect_iff_isCompactObject` (Stacks 07LT): an object of `D(R)` is perfect if and only if it is compact.

For 0ATI, perfectness is closed under isomorphisms, shifts, triangles (two out of three) and retracts, and `R[0]` is perfect, which gives one inclusion; conversely finite free and then finite projective modules lie in the envelope, and a bounded complex of them is built from its terms by triangles. For 07LT, `R[0]` is compact (`isCompactObject_derived_single`, from `isCompactObject_regularModule`) and a weak generator of `D(R)` (`isWeakTriangulatedGenerator_regularModule`, since `R` is a projective separator), so the triangulated envelope of `R[0]` is the class of compact objects (`triangEnvelope_eq_isCompactObject_regularModule`). Compactness is first proved in a small model of `D(R)`, whose existence uses local smallness from K-injective resolutions, and transported along the triangulated comparison equivalence `derivedEquivalence` of two localizations of the homotopy category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0ATI](https://stacks.math.columbia.edu/tag/0ATI) | `isPerfect_eq_triangEnvelope_singleton_regularModule` |  |
| [07LT](https://stacks.math.columbia.edu/tag/07LT) | `isPerfect_iff_isCompactObject` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Characterizing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
