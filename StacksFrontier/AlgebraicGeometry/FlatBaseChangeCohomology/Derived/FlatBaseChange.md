# Canonical higher direct image isomorphisms under flat base change

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.FlatBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a cartesian square `IsPullback g' f' f g` with `g : S' ⟶ S` flat and any sheaf of modules F on X, `higherBaseChangeMap` gives the canonical map `g^* R^i f_* F ⟶ R^i f'_* g'^* F` for i ∈ ℤ. It takes cohomology of the derived comparison at F in degree zero, using the cohomology comparison for exact pullback and the degree-zero-complex comparison for the pulled-back module.

For f quasi-compact and quasi-separated and F quasi-coherent, `isIso_higherBaseChangeMap` applies the derived flat base-change result to show invertibility. `higherBaseChangeIso` bundles the map as an isomorphism. These declarations give the sheaf-valued statement of part (1). The derived statement and the affine-base formula of part (2), announced in the module docstring, are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KH](https://stacks.math.columbia.edu/tag/02KH) | `isIso_higherBaseChangeMap` | part (1), in each degree i |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/FlatBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.cohomologyBaseChangeIso`, `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.cohomologyOver`, `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.isFlat_toShHom_of_isPullback`, `Stacks.AlgebraicGeometry.FlatBaseChangeDerived.isIso_baseChangeMap_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
