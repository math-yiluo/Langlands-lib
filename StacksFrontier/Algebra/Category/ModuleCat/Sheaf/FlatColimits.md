# Flatness of filtered colimits and direct sums of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a sheaf of commutative rings on a site where weak sheafification of abelian groups (in the module universe) exists with locally bijective weak equivalences. In `Stacks.SheafOfModules.FlatColimits`, `isFlat_colimit` says that the colimit of a filtered diagram of flat `O`-module sheaves, indexed by a category small in the module universe, is flat. Here flatness is the library's `AlgebraicGeometry.SheafOfModules.IsFlat`: exactness of tensoring on the right with the sheaf.

The tensor functor of the colimit is identified with the colimit of the tensor functors by `tensorColimitCoconeIsColimit`. A colimit of exact endofunctors is exact for a filtered shape with exact colimits (`exact_colimit_of_exact_functors`); the finite direct sum case follows from the corresponding finite biproduct argument (`exact_colimit_of_exact_finite_family`). The module-sheaf application uses exactness of filtered colimits in this category.

The theorem `isFlat_coproduct_finite` treats finite families, and `isFlat_coproduct` treats arbitrary families in the module universe by expressing their coproduct as the filtered colimit of the finite subcoproducts. The ring universe need not equal the module universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03EU](https://stacks.math.columbia.edu/tag/03EU) | `isFlat_colimit` | part (2), filtered colimits |
| [05NG](https://stacks.math.columbia.edu/tag/05NG) | `isFlat_colimit` | filtered_colimits_flat |
| [03EU](https://stacks.math.columbia.edu/tag/03EU) | `isFlat_coproduct` | part (2), direct sums |
| [05NG](https://stacks.math.columbia.edu/tag/05NG) | `isFlat_coproduct` | direct_sums_flat |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
