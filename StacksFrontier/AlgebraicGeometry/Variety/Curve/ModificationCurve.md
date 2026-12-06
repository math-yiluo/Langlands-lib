# Function fields and dimensions of birational schemes

Module `StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant birational morphism f : X → Y of integral schemes, `IsBirational.surjective_functionFieldMap` gives surjectivity of the map of function fields. The generic point maps to the generic point, and the stalk map there is an isomorphism by birationality.

If f : X → Y is a birational morphism of integral schemes, Y is locally Noetherian, and f is locally of finite type and closed on the underlying spaces, `IsBirational.topologicalKrullDim_eq_of_isClosedMap` gives equality of topological Krull dimensions; dominance follows from birationality. The field-map surjectivity makes the extension algebraic, so the transcendence-degree term of the closed-map dimension formula is zero.

The module docstring also announces that a modification of a curve is a curve; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.6.6 | `IsBirational.topologicalKrullDim_eq_of_isClosedMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Curve/ModificationCurve.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isCurve_comp_of_isModification`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
