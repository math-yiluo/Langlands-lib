# Additivity of Euler characteristic for proper schemes over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.eulerCharacteristic_add_of_shortExact`: for a field k, a proper morphism f : X ⟶ Spec k and a short exact sequence 0 → ℱ₁ → ℱ₂ → ℱ₃ → 0 of coherent `X.Modules`, χ(ℱ₂) = χ(ℱ₁) + χ(ℱ₃), where χ is the library's `eulerCharacteristic k f`. The proof applies the conditional additivity statement `eulerCharacteristic_add_of_shortExact_of_finiteDimensional'`, whose finite-dimensionality hypotheses on the cohomology of ℱ₁ and ℱ₃ are supplied by `finiteDimensional_cohomologyOverField_of_isProper`; so finite dimensionality is not a hypothesis here.

The module docstring also lists, as a main result, a theorem that the finiteness statement `CohomologyFiniteDimensionalOverField` holds; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08AA](https://stacks.math.columbia.edu/tag/08AA) | `eulerCharacteristic_add_of_shortExact` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 2.5.2 | `eulerCharacteristic_add_of_shortExact` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/EulerChar/AdditivityUnconditional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.cohomologyFiniteDimensionalOverField`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
