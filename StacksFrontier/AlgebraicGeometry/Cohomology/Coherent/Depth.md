# Depth and Serre conditions for a module sheaf

Module `StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.Depth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `SheafHasDepthAt` says that the stalk of a module sheaf at a point has the specified finite depth over its local ring, using the maximal ideal in the depth calculation; depth is the library's `Module.stacksDepth`, with values in `ℕ∞`. The predicate `SheafHasPropertySk` asks at each point that this depth be at least the lesser of `k` and the dimension of the support of the stalk over its local ring, compared in `WithBot ℕ∞`. The predicate `SheafIsCohenMacaulay` requires this inequality for every natural number `k`.

The definitions themselves do not require coherence or local Noetherianity. These are definitions for sheaves, not a proof relating the Serre conditions to other characterizations of Cohen–Macaulayness. Serre's condition for the scheme itself is the imported `AlgebraicGeometry.HasPropertySk`, which the tag table also lists. The module docstring also announces a predicate for the depth of the scheme at a point; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0341](https://stacks.math.columbia.edu/tag/0341) | `SheafHasDepthAt` | part (1) |
| [0341](https://stacks.math.columbia.edu/tag/0341) | `SheafHasPropertySk` | part (3) |
| [0343](https://stacks.math.columbia.edu/tag/0343) | `SheafIsCohenMacaulay` |  |
| [0341](https://stacks.math.columbia.edu/tag/0341) | `AlgebraicGeometry.HasPropertySk` | part (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.7.2 | `SheafHasPropertySk` | more general |
| EGA | IV 5.7.1 | `SheafIsCohenMacaulay` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/Depth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SchemeHasDepthAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
