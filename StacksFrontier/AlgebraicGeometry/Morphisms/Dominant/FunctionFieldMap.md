# Dominant function-field maps on compatible opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a dominant morphism of integral schemes the induced function-field map `dominantFunctionFieldMap` is obtained by transporting its generic stalk map along equality of the image of the source generic point with the target generic point. Given nonempty opens U of the target and V ⊆ f⁻¹(U) of the source, and a point x ∈ V with f(x) ∈ U, the resulting map carries the rational function represented by a section on the target open to the rational function represented by its pullback on the source open. The file states this both as an equation of ring maps (`appLE_germToFunctionField_commutes`) and elementwise (`dominantFunctionFieldMap_germToFunctionField_of_mem`). The proof moves the transport past a germ (a private lemma, proved by `cases` on the equality of points) and uses the compatibility of stalk maps with germs and restriction.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 6.3.9 | `dominantFunctionFieldMap` |  |
| EGA | II 6.4.9 | `dominantFunctionFieldMap` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/FunctionFieldMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
