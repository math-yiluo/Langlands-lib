# The zero base dimension function over a field

Module `StacksFrontier.AlgebraicGeometry.Chow.Setup.Field`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `fieldBaseDimensionFunction` is the function from the points of Spec k to ℤ taking the value zero. This file defines the function; the dimension-function axioms are not part of the declaration.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02QM](https://stacks.math.columbia.edu/tag/02QM) | `fieldBaseDimensionFunction` | field_base_dimension_function |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/Setup/Field.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
