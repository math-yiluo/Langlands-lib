# Perfect modules and finite projective resolutions

Module `StacksFrontier.Homology.Perfect.Module`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, `isPerfectModule_iff_exists_finite_projective_resolution` characterizes perfectness of M[0]: there must be an augmented module resolution by finitely generated projective modules, with zero terms in indices greater than some d ≥ 0. This is an exact resolution, including injectivity at the highest possible nonzero term if d > 0, not merely a finite projective approximation.

From a bounded finite projective complex representing M[0], split the exact upper-degree cycle sequences downward to obtain a finite projective cycle module at degree zero. Good truncation and reindexing give the desired resolution. Conversely, placing the resolution in cochain degrees [−d, 0] gives a bounded finite projective model of M[0].

The module docstring also announces that flat base change preserves perfect modules, which is not in the file.

Reference: Stacks Tag [066Q](https://stacks.math.columbia.edu/tag/066Q).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [066Q](https://stacks.math.columbia.edu/tag/066Q) | `isPerfectModule_iff_exists_finite_projective_resolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/Module.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.isPerfectModule_tensorProduct_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
