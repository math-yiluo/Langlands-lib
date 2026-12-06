# Finite presentation of a factor in a composite

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Finite presentation of a composite can imply finite presentation of its first factor, given hypotheses on the second factor.

For maps f from X to Y and g from Y to S, `AlgebraicGeometry.stacks_locallyOfFinitePresentation_of_comp` gives local finite presentation of f when `f ≫ g` is locally of finite presentation and g is locally of finite type. `finitePresentation_of_comp` gives finite presentation of f when the composite is of finite presentation and g is both locally of finite type and quasi-separated.

The local proof reduces to affine opens of S, Y, and X and applies `RingHom.FinitePresentation.of_comp_finiteType`. The global statement also obtains quasi-compactness and quasi-separatedness of f from the composition lemmas.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02FV](https://stacks.math.columbia.edu/tag/02FV) | `stacks_locallyOfFinitePresentation_of_comp` | part (1) |
| [02FV](https://stacks.math.columbia.edu/tag/02FV) | `finitePresentation_of_comp` | part (2) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.locallyOfFinitePresentation_of_comp` is `AlgebraicGeometry.stacks_locallyOfFinitePresentation_of_comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
