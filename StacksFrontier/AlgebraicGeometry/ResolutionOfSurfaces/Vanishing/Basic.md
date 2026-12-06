# The vanishing situation for a local surface modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.VanishingSituation` (Tag 0AX8) consists of a two-dimensional Noetherian normal local domain `A`, a modification `f : X ⟶ Spec A`, and an enumeration `Fin r ≃` (irreducible components of the fibre of `f` over the closed point), so without repetitions or omissions. `base` is `Spec A`, `closedPoint` its closed point, and `puncturedSpectrumOpen` the complement of that point. The instances `source_isIntegral` and `isProper` extract integrality of `X` and properness of `f` from the modification. The enumeration is input rather than a finiteness theorem here.

The module docstring also lists the special fibre, its components as a function, and the punctured spectrum as a scheme; these definitions are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AX8](https://stacks.math.columbia.edu/tag/0AX8) | `VanishingSituation` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Vanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 19 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.VanishingSituation.component`, `AlgebraicGeometry.VanishingSituation.component_injective`, `AlgebraicGeometry.VanishingSituation.component_mem_irreducibleComponents`, `AlgebraicGeometry.VanishingSituation.exists_component_eq`, `AlgebraicGeometry.VanishingSituation.maximalIdeal`, `AlgebraicGeometry.VanishingSituation.puncturedSpectrum`, `AlgebraicGeometry.VanishingSituation.specialFiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
