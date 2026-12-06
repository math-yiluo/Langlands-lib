# Canonical derived tensor with an independent site-object universe

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed site whose objects have their own universe, `canonicalDerivedTensorProduct` packages the derived tensor bifunctor, its K-flat comparisons and comparison map to the ordinary total tensor, and its separate triangulated exactness with compatible shifts. It is `derivedTensorProductOfExact` applied to the shift-coherence and exactness instances of `derivedTensorBifunctor`, made opaque with `irreducible_def`; `canonicalDerivedTensorProduct_def` is the defining equation. The abbreviation `derivedTensorProductFunctor` exposes its underlying bifunctor on the unbounded derived category.

The site morphisms, structure sheaf sections and module sections still share one universe. Sheafification and the local-bijection condition, additivity in each argument, the relevant totalizations, and a derived category are assumed. The module docstring also announces the existence statement for the derived tensor product as a theorem; that theorem is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YU](https://stacks.math.columbia.edu/tag/06YU) | `canonicalDerivedTensorProduct` | the derived tensor product, at a site whose objects form a type in an arbitrary universe while its morphisms, structure sheaf and modules lie in one universe |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.canonicalDerivedTensorProduct_eq`, `Stacks.SheafOfModules.canonicalDerivedTensorProduct_tensor`, `Stacks.SheafOfModules.exists_derivedTensorProduct`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
