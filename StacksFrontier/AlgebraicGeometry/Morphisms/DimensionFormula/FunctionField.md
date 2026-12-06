# The function-field map and its formula on germs

Module `StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a dominant morphism of integral schemes. `genericPoint_eq_of_isDominant`: f sends the generic point of X to that of Y. `Scheme.Hom.stacksFunctionFieldMap` is the induced map R(Y) → R(X): the stalk map of f at the generic point, precomposed with the specialization map of stalks of Y.

`Scheme.Hom.germ_functionFieldMap`: for opens U of Y and V of X with V ⊆ f⁻¹(U), containing the generic points, the germ at the generic point of Y followed by this map equals `f.appLE U V` followed by the germ at the generic point of X. `Scheme.Hom.functionFieldMap_germToFunctionField` is the same for nonempty U and V, written with `germToFunctionField`.

The module docstring also announces that the extension of function fields has the transcendence degree of the extension of section rings; the file does not hold that result.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 8.2.7 | `Scheme.Hom.stacksFunctionFieldMap` |  |
| EGA | II 6.3.9 | `Scheme.Hom.stacksFunctionFieldMap` |  |
| EGA | II 6.4.9 | `Scheme.Hom.stacksFunctionFieldMap` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/DimensionFormula/FunctionField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.trdeg_functionField_eq_trdeg_appLE`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.functionFieldMap` is `AlgebraicGeometry.Scheme.Hom.stacksFunctionFieldMap` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
